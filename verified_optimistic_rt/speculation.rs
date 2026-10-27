//! Speculative execution for one transaction.
//! Each invocation records reads and buffers writes; a retry creates a fresh speculative output.
//! The validator checks the reads before committing the writes and returning the result.
//! Execution evidence binds a callback's complete output and read sequence to the storage it read.
//! `call_task` is the trusted adapter that turns a callback panic into `None`.
// Postconditions name a `&mut` argument's entry value with `old` and its exit value with `final`.
#![verifier::deprecated_postcondition_mut_ref_style(false)]

use crate::framework::spec::task::{reads_determine_output, TaskSemantics};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// Objects named by a read sequence.
pub open spec fn read_set(reads: Seq<ObjId>) -> ISet<ObjId> {
    ISet::new(|obj: ObjId| exists|i: int| 0 <= i < reads.len() && #[trigger] reads[i] == obj)
}

/// Values a view reads; a retry also sees objects this epoch committed in `epoch_local_committed`.
pub(super) open spec fn view_values<S: OptimisticCommitStore>(
    store: StoreHandle<S, Optimistic>,
    epoch_local_committed: Option<&StoreHandle<S, Optimistic>>,
) -> IMap<ObjId, S::Value> {
    match epoch_local_committed {
        Some(epoch_local_committed) => store.layered_values(*epoch_local_committed),
        None => store.values(),
    }
}

/// Read access for one callback invocation, with a fresh read sequence.
/// Each read records its object, including repeated reads and absent objects.
/// `get` is the only way to read storage through the view, and it always records the read.
#[verifier::reject_recursive_types(S)]
pub struct ReadView<'a, S: OptimisticCommitStore> {
    store: &'a StoreHandle<S, Optimistic>,
    // A retry reads the objects this epoch committed from the epoch-local committed store.
    epoch_local_committed: Option<&'a StoreHandle<S, Optimistic>>,
    reads: Vec<ObjId>,
}

impl<'a, S: OptimisticCommitStore> ReadView<'a, S> {
    pub closed spec fn values(&self) -> IMap<ObjId, S::Value> {
        view_values(*self.store, self.epoch_local_committed)
    }

    /// Objects read so far, in order.
    pub closed spec fn reads(&self) -> Seq<ObjId> {
        self.reads@
    }

    /// Return the current value and record the read, even when the object is absent.
    pub fn get(&mut self, object: ObjId) -> (value: Option<S::Value>)
        ensures
            value == old(self).values().get(object),
            final(self).values() == old(self).values(),
            final(self).reads() == old(self).reads().push(object),
    {
        let value = self.read_layered(&object);
        self.reads.push(object);
        value
    }

    /// Read the epoch-local committed store first on retry, otherwise the store.
    fn read_layered(&self, object: &ObjId) -> (value: Option<S::Value>)
        ensures
            value == self.values().get(*object),
    {
        match self.epoch_local_committed {
            Some(epoch_local_committed) => match epoch_local_committed.read(object) {
                Some(value) => Some(value),
                None => self.store.read(object),
            },
            None => self.store.read(object),
        }
    }
}

/// Callback contract: from a fresh view, the callback returns `semantics` of the view's values.
/// Its read set must cover every object that output depends on, including branch-dependent reads.
/// Verus checks it for verified callbacks; otherwise it is the deterministic-task assumption.
#[verifier::prophetic]
pub open spec fn deterministic_optimistic_task<S: OptimisticCommitStore, F, R>(
    task: F,
    semantics: TaskSemantics<S::Value, R>,
) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) {
    forall|view: &mut ReadView<S>, out: (R, Vec<(ObjId, S::Value)>)| #[trigger]
        task.ensures((view,), out) && view.reads().len() == 0 ==> {
            &&& semantics(view.values()).result == out.0
            &&& semantics(view.values()).writes == out.1@
            &&& reads_determine_output(semantics, view.values(), read_set(final(view).reads()))
        }
}

/// A retry can change reads, writes, and result without changing the transaction identity.
/// Only `speculate` constructs this evidence, binding all three to the invocation that `call_task` reports.
/// Private fields prevent the validator from relabeling or mixing initial and retry outputs.
pub(super) tracked struct Execution<F, V, R> {
    ghost task: F,
    ghost task_id: nat,
    // Shared store state visible to this callback, including objects it did not read.
    // This proof-only map binds the callback's input view to its output; it is not copied at runtime.
    ghost input_state: IMap<ObjId, V>,
    // Objects read in order; each read value is input_state.get(object).
    ghost reads: Seq<ObjId>,
    // Buffered (object, value) pairs returned by the callback.
    ghost writes: Seq<(ObjId, V)>,
    ghost result: R,
}

impl<F, V, R> Execution<F, V, R> {
    // Some call from a fresh view of `input_state` made these reads and returned this output.
    // Only `speculate` constructs the evidence, so the call is the one that ran.
    // `view` is the view at entry; `final(view)` is the view when the callback's borrow ends.
    // `final` refers to a future value, so this spec and its callers are prophetic.
    #[verifier::prophetic]
    pub(super) closed spec fn invoked<S: OptimisticCommitStore<Value = V>>(self) -> bool where
        F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>),
     {
        exists|view: &mut ReadView<S>, output: (R, Vec<(ObjId, V)>)|
            {
                &&& #[trigger] self.task.ensures((view,), output)
                &&& view.values() == self.input_state
                &&& view.reads() == Seq::<ObjId>::empty()
                &&& final(view).reads() == self.reads
                &&& output.0 == self.result
                &&& output.1@ == self.writes
            }
    }

    /// The recorded attempt's output and read set match `semantics` at its input values.
    pub(super) proof fn lemma_matches_semantics<S: OptimisticCommitStore<Value = V>>(
        self,
        semantics: TaskSemantics<V, R>,
    ) where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>)
        requires
            self.invoked::<S>(),
            deterministic_optimistic_task::<S, F, R>(self.task(), semantics),
        ensures
            semantics(self.input_state()).result == self.result(),
            semantics(self.input_state()).writes == self.writes(),
            reads_determine_output(semantics, self.input_state(), read_set(self.reads())),
    {
        let (view, output) = choose|view: &mut ReadView<S>, output: (R, Vec<(ObjId, V)>)|
            {
                &&& #[trigger] self.task.ensures((view,), output)
                &&& view.values() == self.input_state
                &&& view.reads() == Seq::<ObjId>::empty()
                &&& final(view).reads() == self.reads
                &&& output.0 == self.result
                &&& output.1@ == self.writes
            };
    }

    // Open contracts expose these identity facts without exposing private fields.
    pub(super) closed spec fn task(self) -> F {
        self.task
    }

    pub(super) closed spec fn task_id(self) -> nat {
        self.task_id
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

/// Output of one callback invocation; writes remain buffered until commit.
/// A retry replaces this entire value, including its reads, writes, and result.
pub(super) struct Speculation<F, V, R> {
    pub(super) reads: Vec<ObjId>,
    pub(super) writes: Vec<(ObjId, V)>,
    pub(super) result: R,
    pub(super) execution: Tracked<Execution<F, V, R>>,
}

impl<F, V, R> Speculation<F, V, R> {
    pub(super) open spec fn wf(self) -> bool {
        &&& self.reads@ == self.execution@.reads()
        &&& self.writes@ == self.execution@.writes()
        &&& self.result == self.execution@.result()
    }

    /// One invocation of `task` that read `values`.
    #[verifier::prophetic]
    pub(super) open spec fn from<S: OptimisticCommitStore<Value = V>>(
        self,
        task: F,
        task_id: nat,
        values: IMap<ObjId, V>,
    ) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>) {
        &&& self.wf()
        &&& self.execution@.invoked::<S>()
        &&& self.execution@.task() == task
        &&& self.execution@.task_id() == task_id
        &&& self.execution@.input_state() == values
    }
}

/// Every call of `task` returns normally, including its storage reads through `ReadView::get`.
/// Verified view code can still panic; Verus never proves this no-panic assumption for a successful epoch.
pub uninterp spec fn does_not_panic<F>(task: F) -> bool;

/// Run one callback invocation; a panic, including one in a storage read, becomes `None`.
/// `Some` states only what Verus derives for a direct call, which passes a reborrow of `view`.
#[verifier::external_body]
fn call_task<S: OptimisticCommitStore, T, F: Fn(&mut ReadView<S>) -> T>(
    task: &F,
    view: &mut ReadView<S>,
) -> (out: Option<T>)
    requires
        forall|r: &mut ReadView<S>| #[trigger] task.requires((r,)),
    ensures
        out matches Some(output) ==> exists|r: &mut ReadView<S>| #[trigger]
            task.ensures((r,), output) && *r == *old(view) && *final(r) == *final(view),
        does_not_panic(*task) ==> out is Some,
{
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| task(view))).ok()
}

/// `task` came back with one invocation that read `values`, or with none after it panicked.
#[verifier::prophetic]
pub(super) open spec fn speculated<S: OptimisticCommitStore, F, R>(
    out: (F, Option<Speculation<F, S::Value, R>>),
    task: F,
    task_id: nat,
    values: IMap<ObjId, S::Value>,
) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) {
    &&& out.0 == task
    &&& match out.1 {
        Some(speculation) => speculation.from::<S>(task, task_id, values),
        None => !does_not_panic(task),
    }
}

/// Speculate with a fresh read sequence, including on retry.
/// Return the task for possible retry, and no speculation if the callback panicked.
pub(super) fn speculate<
    S: OptimisticCommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(
    store: &StoreHandle<S, Optimistic>,
    epoch_local_committed: Option<&StoreHandle<S, Optimistic>>,
    task: F,
    task_id: Ghost<nat>,
) -> (out: (F, Option<Speculation<F, S::Value, R>>))
    requires
        forall|view: &mut ReadView<S>| #[trigger] task.requires((view,)),
    ensures
        speculated::<S, F, R>(out, task, task_id@, view_values(*store, epoch_local_committed)),
{
    // Run the callback on a fresh view; `fresh` keeps the entry state for the proof below.
    let mut view = ReadView::<S> { store, epoch_local_committed, reads: Vec::new() };
    let ghost fresh = view;
    let output = match call_task(&task, &mut view) {
        Some(output) => output,
        None => return (task, None),
    };

    // Package the reads and output as execution evidence.
    // The proof uses `fresh` for inputs and the final view only for its reads, never for its store.
    let reads = view.reads;
    let (result, writes) = output;
    let tracked execution = Execution {
        task,
        task_id: task_id@,
        input_state: view_values(*store, epoch_local_committed),
        reads: reads@,
        writes: writes@,
        result,
    };

    // Witness `invoked` with the call's `&mut` argument: it started as `fresh` and ended as `view`.
    proof {
        let v = choose|v: &mut ReadView<S>| #[trigger]
            task.ensures((v,), output) && *v == fresh && *final(v) == view;
        assert(execution.task.ensures((v,), output));
    }
    (task, Some(Speculation { reads, writes, result, execution: Tracked(execution) }))
}

} // verus!
