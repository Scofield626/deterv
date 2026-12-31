//! Speculative execution for one transaction.
//! Each execution records reads and buffers writes; a retry creates a fresh speculative output.
//! The validator checks the reads before committing the writes and returning the result.
//! Execution evidence binds a task's complete output and read sequence to the storage it read.
//! `invoke_task` is the trusted adapter that turns a task panic into `None`.
//!
//! `spec.rs` holds the no-panic assumption, the view definition, and `invoked_as`.
// Postconditions name a `&mut` argument's entry value with `old` and its exit value with `final`.
#![verifier::deprecated_postcondition_mut_ref_style(false)]

mod spec;

use super::commit_progress::can_execute;
use crate::framework::spec::task::{task_ok, Task, TaskView};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::ObjId;
use crate::verified::opt::spec::read_set;
pub use spec::invoked_as;
use spec::view_values;
use vstd::prelude::*;

verus! {

/// Read access for one task execution, with a fresh read sequence.
/// `get` is the only way to read storage through the view, and it always records the read.
#[verifier::reject_recursive_types(S)]
pub struct ReadView<'a, S: OptimisticCommitStore> {
    store: &'a StoreHandle<S, Optimistic>,
    // A retry reads the objects this epoch committed from the epoch-local committed store.
    epoch_local_committed: Option<&'a StoreHandle<S, Optimistic>>,
    reads: Vec<ObjId>,
}

impl<'a, S: OptimisticCommitStore> TaskView<S::Value> for ReadView<'a, S> {
    /// The epoch-start store; on retry, under this epoch's commits.
    closed spec fn state(&self) -> IMap<ObjId, S::Value> {
        view_values(*self.store, self.epoch_local_committed)
    }

    open spec fn reads(&self) -> ISet<ObjId> {
        read_set(self.read_seq())
    }

    /// Return the current value and record the read, even when the object is absent.
    fn get(&mut self, object: ObjId) -> (value: Option<S::Value>) {
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

        let value = match self.epoch_local_committed {
            Some(epoch_local_committed) => match epoch_local_committed.read(&object) {
                Some(value) => Some(value),
                None => self.store.read(&object),
            },
            None => self.store.read(&object),
        };
        self.reads.push(object);
        value
    }
}

impl<'a, S: OptimisticCommitStore> ReadView<'a, S> {
    /// Objects read so far, in order, including repeated reads.
    pub closed spec fn read_seq(&self) -> Seq<ObjId> {
        self.reads@
    }
}

/// A retry can change reads, writes, and result, but not the task.
/// Only `speculate` constructs this evidence, binding all three to the execution that `invoke_task` reports.
/// Private fields prevent the validator from relabeling or mixing initial and retry outputs.
pub(super) tracked struct Execution<T, V, R> {
    ghost task: T,
    ghost attempts: nat,
    // Shared store state visible to this task, including objects it did not read.
    // This proof-only map binds the task's input view to its output; it is not copied at runtime.
    ghost input_state: IMap<ObjId, V>,
    // Objects read in order; each read value is input_state.get(object).
    ghost reads: Seq<ObjId>,
    // Buffered (object, value) pairs returned by the task.
    ghost writes: Seq<(ObjId, V)>,
    ghost result: R,
}

impl<T, V, R> Execution<T, V, R> {
    // An execution from a fresh view of `input_state` made these reads and returned this output.
    // Only `speculate` constructs the evidence, so the execution took place.
    // `view` is the view at entry; `final(view)` is the view when the task's borrow ends.
    // `final` refers to a future value, so this spec and its callers are prophetic.
    #[verifier::prophetic]
    pub(super) open spec fn invoked<S: OptimisticCommitStore<Value = V>>(self) -> bool where
        T: Task<V, Output = R>,
     {
        exists|view: &mut ReadView<S>, output: (R, Vec<(ObjId, V)>)|
            {
                &&& #[trigger] call_ensures(T::run::<ReadView<S>>, (&self.task(), view), output)
                &&& view.state() == self.input_state()
                &&& view.read_seq() == Seq::<ObjId>::empty()
                &&& final(view).read_seq() == self.reads()
                &&& output.0 == self.result()
                &&& output.1@ == self.writes()
            }
    }

    // Open contracts expose the task without exposing private fields.
    pub(super) closed spec fn task(self) -> T {
        self.task
    }

    pub(super) closed spec fn attempts(self) -> nat {
        self.attempts
    }

    // The validator uses these values to prove its public completion contract.
    pub(super) closed spec fn input_state(self) -> IMap<ObjId, V> {
        self.input_state
    }

    pub(super) closed spec fn reads(self) -> Seq<ObjId> {
        self.reads
    }

    pub(super) closed spec fn writes(self) -> Seq<(ObjId, V)> {
        self.writes
    }

    pub(super) closed spec fn result(self) -> R {
        self.result
    }
}

/// Output of one task execution; writes remain buffered until commit.
/// A retry replaces this entire value, including its reads, writes, and result.
pub(super) struct Speculation<T, V, R> {
    pub(super) reads: Vec<ObjId>,
    pub(super) writes: Vec<(ObjId, V)>,
    pub(super) result: R,
    pub(super) execution: Tracked<Execution<T, V, R>>,
}

impl<T, V, R> Speculation<T, V, R> {
    pub(super) open spec fn wf(self) -> bool {
        &&& self.reads@ == self.execution@.reads()
        &&& self.writes@ == self.execution@.writes()
        &&& self.result == self.execution@.result()
    }
}

/// Invoke `task` once; a panic, including one in a storage read, becomes `None`.
/// `Some` states only what Verus derives for a direct call, which passes a reborrow of `view`.
#[verifier::external_body]
fn invoke_task<S: OptimisticCommitStore, T: Task<S::Value>>(
    task: &T,
    view: &mut ReadView<S>,
) -> (out: Option<(T::Output, Vec<(ObjId, S::Value)>)>)
    ensures
        out matches Some(output) ==> exists|r: &mut ReadView<S>| #[trigger]
            call_ensures(T::run::<ReadView<S>>, (task, r), output) && *r == *old(view) && *final(r)
                == *final(view),
        task_ok(*task) ==> out is Some,
{
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| task.run(view))).ok()
}

/// A single owner carries the attempt count through the worker and validator,
/// even when the input task is Copy. Only this module can extract the task.
pub(super) struct Job<T> {
    task: T,
    attempts: Ghost<nat>,
}

impl<T> Job<T> {
    pub(super) fn new(task: T) -> (job: Self)
        ensures
            job.task() == task,
            job.attempts() == 0,
    {
        Self { task, attempts: Ghost(0) }
    }

    pub(super) closed spec fn task(&self) -> T {
        self.task
    }

    pub(super) closed spec fn attempts(&self) -> nat {
        self.attempts@
    }
}

pub(super) type Attempt<T, V, R> = (Job<T>, Option<Speculation<T, V, R>>);

/// `task` came back with one execution that read `values`, or with none after it panicked.
#[verifier::prophetic]
pub(super) open spec fn speculated<S: OptimisticCommitStore, T, R>(
    out: Attempt<T, S::Value, R>,
    task: T,
    values: IMap<ObjId, S::Value>,
) -> bool where T: Task<S::Value, Output = R> {
    &&& out.0.task() == task
    &&& match out.1 {
        Some(speculation) => {
            let e = speculation.execution@;
            &&& speculation.wf()
            &&& e.invoked::<S>()
            &&& e.task() == task
            &&& e.attempts() == out.0.attempts()
            &&& e.input_state() == values
        },
        None => !task_ok(task),
    }
}

/// The only attempt made by a worker.
#[verifier::prophetic]
pub(super) open spec fn initial<S: OptimisticCommitStore, T, R>(
    out: Attempt<T, S::Value, R>,
    task: T,
    values: IMap<ObjId, S::Value>,
) -> bool where T: Task<S::Value, Output = R> {
    out.0.attempts() == 1 && speculated::<S, T, R>(out, task, values)
}

/// Speculate with a fresh read sequence, including on retry.
/// Return the task for possible retry, and no speculation if it panicked.
pub(super) fn speculate<S: OptimisticCommitStore, R, T: Task<S::Value, Output = R>>(
    store: &StoreHandle<S, Optimistic>,
    epoch_local_committed: Option<&StoreHandle<S, Optimistic>>,
    job: Job<T>,
) -> (out: Attempt<T, S::Value, R>)
    requires
        can_execute(job.attempts()),
    ensures
        out.0.attempts() == job.attempts() + 1,
        speculated::<S, T, R>(out, job.task(), view_values(*store, epoch_local_committed)),
{
    let task = job.task;
    let ghost attempts = job.attempts@ + 1;
    // Invoke the task on a fresh view; `fresh` keeps the entry state for the proof below.
    let mut view = ReadView::<S> { store, epoch_local_committed, reads: Vec::new() };
    let ghost fresh = view;
    let output = match invoke_task(&task, &mut view) {
        Some(output) => output,
        None => return (Job { task, attempts: Ghost(attempts) }, None),
    };

    // Package the reads and output as execution evidence.
    // The proof uses `fresh` for inputs and the final view only for its reads, never for its store.
    let reads = view.reads;
    let (result, writes) = output;
    let tracked execution = Execution {
        task,
        attempts,
        input_state: view_values(*store, epoch_local_committed),
        reads: reads@,
        writes: writes@,
        result,
    };

    // Witness `invoked` with `invoke_task`'s `&mut` argument: it started as `fresh` and ended as `view`.
    proof {
        let v = choose|v: &mut ReadView<S>| #[trigger]
            call_ensures(T::run::<ReadView<S>>, (&task, v), output) && *v == fresh && *final(v)
                == view;
        assert(call_ensures(T::run::<ReadView<S>>, (&execution.task(), v), output));
    }
    (
        Job { task, attempts: Ghost(attempts) },
        Some(Speculation { reads, writes, result, execution: Tracked(execution) }),
    )
}

} // verus!
