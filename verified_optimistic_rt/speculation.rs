//! Speculative execution for one transaction.
//!
//! `ReadView` supplies values and records the version of each read.
//! `Speculation` holds those reads and the callback's buffered writes and result.
//! Its private `Execution` evidence binds them to one invocation and is erased at runtime.
//! A retry creates a fresh view and replaces the complete speculative output.
use super::validation::reads_match;
use crate::framework::store::{StoreHandle, Versioned, VersionedCommitStore};
use crate::framework::types::{ObjId, SeqNum};
use std::sync::Arc;
use vstd::cell::invcell::InvCell;
use vstd::predicate::Predicate;
use vstd::prelude::*;

verus! {

/// Every recorded read observed its version in `versions`.
struct ReadsMatch {
    versions: IMap<ObjId, SeqNum>,
}

impl Predicate<Vec<(ObjId, SeqNum)>> for ReadsMatch {
    closed spec fn predicate(&self, reads: Vec<(ObjId, SeqNum)>) -> bool {
        reads_match(reads@, self.versions)
    }
}

/// Read access for one callback invocation, with a fresh read sequence.
/// Each read records its object and version, including repeated reads and absent objects.
/// The callback only borrows the view, so its reads stay tied to this storage.
#[verifier::reject_recursive_types(S)]
pub struct ReadView<'a, S: VersionedCommitStore> {
    store: &'a StoreHandle<S, Versioned>,
    reads: InvCell<Vec<(ObjId, SeqNum)>, ReadsMatch>,
}

impl<'a, S: VersionedCommitStore> ReadView<'a, S> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.reads.predicate() == (ReadsMatch { versions: self.store.versions() })
    }

    /// Start an empty read sequence tied to this storage's versions.
    fn new(store: &'a StoreHandle<S, Versioned>) -> (view: Self)
        ensures
            view.store == store,
    {
        let ghost observed = ReadsMatch { versions: store.versions() };
        ReadView { store, reads: InvCell::new(Vec::new(), Ghost(observed)) }
    }

    pub closed spec fn values(&self) -> IMap<ObjId, S::Value> {
        self.store.values()
    }

    /// Return the current value and record its version, even when the object is absent.
    pub fn get(&self, object: ObjId) -> (value: Option<S::Value>)
        ensures
            value == self.values().get(object),
    {
        proof {
            use_type_invariant(self);
        }
        let (value, version) = self.store.read(&object);

        // Temporarily take the sequence out of the cell, then restore it with this observation.
        let mut reads = self.reads.replace(Vec::new());
        reads.push((object, version));
        self.reads.set(reads);
        value
    }

    /// Finish the invocation's read sequence, preserving its link to storage versions.
    fn into_reads(self) -> (reads: Vec<(ObjId, SeqNum)>)
        ensures
            reads_match(reads@, self.store.versions()),
    {
        proof {
            use_type_invariant(&self);
        }
        self.reads.into_inner()
    }
}

/// A retry can change reads, writes, and result without changing the transaction identity.
/// Only `speculate` constructs this evidence, binding all three to one verified callback invocation.
/// Private fields prevent the coordinator from relabeling or mixing initial and retry outputs.
pub(super) tracked struct Execution<F, V, R> {
    ghost task: F,
    ghost task_id: nat,
    // Shared store state visible to this callback, including objects it did not read.
    // This proof-only map binds the callback's input view to its output; it is not copied at runtime.
    ghost input_state: IMap<ObjId, V>,
    // Recorded (object, version) pairs; each read value is input_state.get(object).
    ghost reads: Seq<(ObjId, SeqNum)>,
    // Buffered (object, value) pairs returned by the callback.
    ghost writes: Seq<(ObjId, V)>,
    ghost result: R,
}

impl<F, V, R> Execution<F, V, R> {
    // The callback returned this result and these writes from a view of `input_state`.
    pub(super) closed spec fn invoked<S: VersionedCommitStore<Value = V>>(self) -> bool where
        F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, V)>),
     {
        exists|view: &ReadView<S>, output: (R, Vec<(ObjId, V)>)|
            {
                &&& #[trigger] self.task.ensures((view,), output)
                &&& view.values() == self.input_state
                &&& output.0 == self.result
                &&& output.1@ == self.writes
            }
    }

    // Open contracts expose these identity facts without exposing private fields.
    pub(super) closed spec fn task(self) -> F {
        self.task
    }

    pub(super) closed spec fn task_id(self) -> nat {
        self.task_id
    }

    // The coordinator uses these values to prove its public completion contract.
    pub(super) closed spec fn input_state(self) -> IMap<ObjId, V> {
        self.input_state
    }

    pub(super) closed spec fn reads(self) -> Seq<(ObjId, SeqNum)> {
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
    pub(super) reads: Vec<(ObjId, SeqNum)>,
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

    /// One invocation of `task` that read `store`.
    pub(super) open spec fn from<S: VersionedCommitStore<Value = V>>(
        self,
        task: F,
        task_id: nat,
        store: StoreHandle<S, Versioned>,
    ) -> bool where F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, V)>) {
        &&& self.wf()
        &&& self.execution@.invoked::<S>()
        &&& self.execution@.task() == task
        &&& self.execution@.task_id() == task_id
        &&& self.execution@.input_state() == store.values()
        &&& reads_match(self.reads@, store.versions())
    }
}

/// Speculate with a fresh read sequence, including on retry.
/// Return the task for possible retry.
pub(super) async fn speculate<
    S: VersionedCommitStore,
    R,
    F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(store: Arc<StoreHandle<S, Versioned>>, task: F, task_id: Ghost<nat>) -> (out: (
    F,
    Speculation<F, S::Value, R>,
))
    requires
        forall|view: &ReadView<S>| #[trigger] task.requires((view,)),
    ensures
        out.0 == task,
        out.1.from::<S>(task, task_id@, *store),
{
    // Run the callback against unchanged storage and collect its observations.
    let view = ReadView::new(&store);
    let output = task(&view);
    let reads = view.into_reads();

    // Bind the complete callback output before moving its result and writes.
    let tracked execution;
    proof {
        execution =
        Execution {
            task,
            task_id: task_id@,
            input_state: store.values(),
            reads: reads@,
            writes: output.1@,
            result: output.0,
        };
        assert(execution.task.ensures((&view,), output));
    }

    let (result, writes) = output;
    (task, Speculation { reads, writes, result, execution: Tracked(execution) })
}

} // verus!
