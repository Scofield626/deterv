#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Speculative execution for one transaction.
//! Each invocation records reads and buffers writes; a retry creates a fresh speculative output.
//! The coordinator validates the reads before committing the writes and returning the result.
//! Execution evidence binds a callback's complete output to its read observations.
use crate::framework::permissions::PermitList;
use crate::framework::store::{StoreHandle, Versioned, VersionedCommitStore};
use crate::framework::types::ObjId;
use crate::framework::versioned_store::ReadObservation as Observation;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::std_specs::hash::*;

verus! {

broadcast use {group_hash_axioms, vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

/// Read access for one callback invocation, with a fresh observation sequence.
/// Each call records its version, including repeated reads and absent objects.
#[verifier::reject_recursive_types(S)]
pub struct ReadView<'a, S: VersionedCommitStore> {
    store: &'a StoreHandle<S, Versioned>,
    reads: Vec<Observation>,
}

impl<'a, S: VersionedCommitStore> ReadView<'a, S> {
    pub closed spec fn reads(&self) -> Set<u64> {
        self.reads@.map_values(|read: Observation| read.object().id).to_set()
    }

    pub fn get(&mut self, object: ObjId) -> (value: Option<S::Value>)
        ensures
            self.reads() == old(self).reads().insert(object.id),
    {
        let (value, observation) = self.store.observe(object);
        let ghost before = self.reads@;
        self.reads.push(observation);
        assert(self.reads@.map_values(|read: Observation| read.object().id) =~= before.map_values(
            |read: Observation| read.object().id,
        ).push(object.id));
        value
    }
}

/// A retry can change reads, writes, and result without changing the transaction identity.
/// Only `speculate` constructs this evidence, binding all three to one verified callback invocation.
/// Private fields prevent the coordinator from relabeling or mixing initial and retry outputs.
pub(super) tracked struct Execution<F, V, R> {
    ghost task: F,
    ghost task_id: nat,
    ghost reads: Seq<Observation>,
    ghost writes: Seq<(ObjId, V)>,
    ghost result: R,
}

impl<F, V, R> Execution<F, V, R> {
    // Bind the returned result and writes to the reads made by the same callback invocation.
    // `view` describes the callback input, whose read set starts empty.
    // `mut_ref_future(view)` describes the value when that mutable borrow ends, including the callback's read observations.
    // `#[verifier::prophetic]` marks this predicate's dependence on that final borrow value.
    // Spec predicates that call it also need the attribute, up to `EpochOutput::completed`.
    // `speculate` proves these facts from the verified callback invocation after its borrow ends.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    #[verifier::prophetic]
    pub(super) closed spec fn invoked<S: VersionedCommitStore<Value = V>>(
        self,
        store_id: Loc,
    ) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>) {
        exists|view: &mut ReadView<S>, output: (R, Vec<(ObjId, V)>)| #[trigger]
            self.task.ensures((view,), output) && view.store.id() == store_id && view.reads@.len()
                == 0 && mut_ref_future(view).reads@ == self.reads && output.0 == self.result
                && output.1@ == self.writes
    }

    // Open contracts expose these identity facts without exposing private fields.
    pub(super) closed spec fn task(self) -> F {
        self.task
    }

    pub(super) closed spec fn task_id(self) -> nat {
        self.task_id
    }

    // The coordinator uses these values to prove its public completion contract.
    pub(super) closed spec fn reads(self) -> Seq<Observation> {
        self.reads
    }

    pub(super) closed spec fn writes(self) -> Seq<(ObjId, V)> {
        self.writes
    }

    pub(super) closed spec fn result(self) -> R {
        self.result
    }

    /// Compare every observation, including repeated and absent reads, with its input permit.
    pub(super) open spec fn reads_match_permits(self, permits: PermitList) -> bool {
        forall|i: int|
            0 <= i < self.reads().len() ==> {
                let read = #[trigger] self.reads()[i];
                &&& permits.versions().contains_key(read.object())
                &&& permits.versions()[read.object()] == read.version()
            }
    }
}

/// Output of one callback invocation; writes remain buffered until commit.
/// A retry replaces this entire value, including its reads, writes, and result.
pub(super) struct Speculation<F, V, R> {
    pub(super) reads: Vec<Observation>,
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

    #[verifier::prophetic]
    pub(super) open spec fn from<S: VersionedCommitStore<Value = V>>(
        self,
        task: F,
        task_id: nat,
        store_id: Loc,
    ) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>) {
        &&& self.wf()
        &&& self.execution@.invoked::<S>(store_id)
        &&& self.execution@.task() == task
        &&& self.execution@.task_id() == task_id
    }
}

/// Speculate with a fresh read set, including on retry.
/// Return the task for possible retry; observations grant no write permission.
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub(super) async fn speculate<
    S: VersionedCommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(store: Arc<StoreHandle<S, Versioned>>, task: F, task_id: Ghost<nat>) -> (out: (
    F,
    Speculation<F, S::Value, R>,
))
    requires
        forall|view: &mut ReadView<S>|
            view.reads().is_empty() ==> #[trigger] task.requires((view,)),
    ensures
        out.0 == task,
        out.1.from::<S>(task, task_id@, store.id()),
{
    let mut view = ReadView { store: &store, reads: Vec::new() };
    let output = task(&mut view);
    // The callback's borrow has ended, so its final observations equal the current `view.reads`.
    assert(exists|call: &mut ReadView<S>| #[trigger]
        task.ensures((call,), output) && call.reads@.len() == 0 && mut_ref_future(call).reads@
            == view.reads@ && *call.store == *store);
    let ghost returned = output;
    let (result, writes) = output;
    let tracked execution = Execution {
        task,
        task_id: task_id@,
        reads: view.reads@,
        writes: writes@,
        result,
    };
    proof {
        let call = choose|call: &mut ReadView<S>| #[trigger]
            task.ensures((call,), returned) && call.reads@.len() == 0 && mut_ref_future(call).reads@
                == view.reads@ && *call.store == *store;
        assert(execution.task.ensures((call,), returned));
        assert(execution.invoked::<S>(store.id()));
    }
    (task, Speculation { reads: view.reads, writes, result, execution: Tracked(execution) })
}

} // verus!
