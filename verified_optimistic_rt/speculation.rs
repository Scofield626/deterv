#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Speculative execution for one transaction.
//! Each invocation records reads and buffers writes; a retry creates a fresh speculative output.
//! The coordinator validates the reads before committing the writes and returning the result.
//! Execution evidence binds a callback's complete output to its recorded reads and read ticket.
use super::phase::EpochPhase;
use crate::framework::permissions::PermitList;
use crate::framework::spec::sequential::{sequential_execution, Transaction};
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::ObjId;
use std::collections::HashSet;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::std_specs::hash::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use group_hash_axioms;

/// Read access for one callback invocation, with a fresh set of accessed object IDs.
/// The set includes absent objects and records repeated reads only once.
#[verifier::reject_recursive_types(S)]
pub struct ReadView<'a, S: CommitStore> {
    store: &'a StoreHandle<S, ReadWrite>,
    reads: HashSet<u64>,
}

impl<'a, S: CommitStore> ReadView<'a, S> {
    pub closed spec fn reads(&self) -> Set<u64> {
        self.reads@
    }

    pub fn get(&mut self, object: ObjId) -> (value: Option<S::Value>)
        ensures
            self.reads() == old(self).reads().insert(object.id),
    {
        self.reads.insert(object.id);
        self.store.read(&object)
    }
}

/// A retry can change reads, writes, and result without changing the transaction identity.
/// Only `speculate` constructs this evidence, binding all three to one verified callback invocation.
/// Private fields prevent the coordinator from relabeling or mixing initial and retry outputs.
pub(super) tracked struct Execution<F, V, R> {
    ghost task: F,
    ghost epoch: InstanceId,
    ghost task_id: nat,
    ghost log_prefix_len: nat,
    ghost reads: Set<u64>,
    ghost writes: Seq<(ObjId, V)>,
    ghost result: R,
}

impl<F, V, R> Execution<F, V, R> {
    // Bind the returned result and writes to the reads made by the same callback invocation.
    // `view` describes the callback input, whose read set starts empty.
    // `mut_ref_future(view)` describes the value when that mutable borrow ends, including the callback's recorded reads.
    // `#[verifier::prophetic]` marks this predicate's dependence on that final borrow value.
    // Spec predicates that call it also need the attribute, up to `EpochOutput::completed`.
    // `speculate` proves these facts from the verified callback invocation after its borrow ends.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    #[verifier::prophetic]
    pub(super) closed spec fn invoked<S: CommitStore<Value = V>>(
        self,
        store: StoreHandle<S, ReadWrite>,
    ) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>) {
        exists|view: &mut ReadView<S>, output: (R, Vec<(ObjId, V)>)| #[trigger]
            self.task.ensures((view,), output) && *view.store == store && view.reads@.is_empty()
                && mut_ref_future(view).reads@ == self.reads && output.0 == self.result && output.1@
                == self.writes
    }

    // Open contracts expose these identity facts without exposing private fields.
    pub(super) closed spec fn task(self) -> F {
        self.task
    }

    pub(super) closed spec fn epoch(self) -> InstanceId {
        self.epoch
    }

    pub(super) closed spec fn task_id(self) -> nat {
        self.task_id
    }

    pub(super) closed spec fn log_prefix_len(self) -> nat {
        self.log_prefix_len
    }

    // The coordinator uses these values to prove its public completion contract.
    pub(super) closed spec fn reads(self) -> Set<u64> {
        self.reads
    }

    pub(super) closed spec fn writes(self) -> Seq<(ObjId, V)> {
        self.writes
    }

    pub(super) closed spec fn result(self) -> R {
        self.result
    }

    /// Read versions come from this invocation's stable committed prefix.
    /// Each read must match the corresponding permit supplied to commit.
    pub(super) open spec fn reads_match_permits(
        self,
        log: Seq<Transaction>,
        permits: PermitList,
    ) -> bool {
        &&& self.log_prefix_len() <= log.len()
        &&& forall|key: u64| #[trigger]
            self.reads().contains(key) ==> {
                let obj = ObjId { id: key };
                &&& permits.versions().contains_key(obj)
                &&& permits.versions()[obj] == sequential_execution(
                    log.take(self.log_prefix_len() as int),
                ).get_version(obj)
            }
    }
}

/// Output of one callback invocation; writes remain buffered until commit.
/// A retry replaces this entire value, including its reads, writes, and result.
pub(super) struct Speculation<F, V, R> {
    pub(super) reads: HashSet<u64>,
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
    pub(super) open spec fn from<S: CommitStore<Value = V>>(
        self,
        task: F,
        epoch: InstanceId,
        task_id: nat,
        log_prefix_len: nat,
        store: StoreHandle<S, ReadWrite>,
    ) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>) {
        &&& self.wf()
        &&& self.execution@.invoked(store)
        &&& self.execution@.task() == task
        &&& self.execution@.epoch() == epoch
        &&& self.execution@.task_id() == task_id
        &&& self.execution@.log_prefix_len() == log_prefix_len
    }
}

/// Speculate with a fresh read set, including on retry.
/// Return the task for possible retry and the ticket for retirement after the coordinator joins.
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub(super) async fn speculate<
    S: CommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(store: Arc<StoreHandle<S, ReadWrite>>, task: F, ticket: Tracked<EpochPhase::tickets>) -> (out: (
    F,
    Speculation<F, S::Value, R>,
    Tracked<EpochPhase::tickets>,
))
    requires
        forall|view: &mut ReadView<S>|
            view.reads().is_empty() ==> #[trigger] task.requires((view,)),
    ensures
        out.0 == task,
        out.1.from(task, ticket@.instance_id(), ticket@.element().0, ticket@.element().1, *store),
        out.2@ == ticket@,
{
    let mut view = ReadView { store: &store, reads: HashSet::new() };
    let output = task(&mut view);
    // The callback's borrow has ended, so its final read set equals the current `view.reads`.
    assert(exists|call: &mut ReadView<S>| #[trigger]
        task.ensures((call,), output) && call.reads@.is_empty() && mut_ref_future(call).reads@
            == view.reads@ && *call.store == *store);
    let ghost returned = output;
    let (result, writes) = output;
    let tracked execution = Execution {
        task,
        epoch: ticket@.instance_id(),
        task_id: ticket@.element().0,
        log_prefix_len: ticket@.element().1,
        reads: view.reads@,
        writes: writes@,
        result,
    };
    proof {
        let call = choose|call: &mut ReadView<S>| #[trigger]
            task.ensures((call,), returned) && call.reads@.is_empty() && mut_ref_future(call).reads@
                == view.reads@ && *call.store == *store;
        assert(execution.task.ensures((call,), returned));
        assert(execution.invoked::<S>(*store));
    }
    (task, Speculation { reads: view.reads, writes, result, execution: Tracked(execution) }, ticket)
}

} // verus!
