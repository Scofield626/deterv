#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Execution evidence binds a callback's complete output to its recorded reads and read ticket.
use super::phase::EpochPhase;
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::ObjId;
use std::collections::HashSet;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::std_specs::hash::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use group_hash_axioms;

/// Record every object read through the task facade, including absent objects.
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

/// Only `execute` constructs this evidence, after the verified callback invocation.
/// Private fields prevent the coordinator from relabeling or mixing attempt outputs.
pub(super) tracked struct Execution<F, V, R> {
    ghost task: F,
    ghost epoch: InstanceId,
    ghost task_id: nat,
    ghost prefix: nat,
    ghost reads: Set<u64>,
    ghost writes: Seq<(ObjId, V)>,
    ghost result: R,
}

impl<F, V, R> Execution<F, V, R> {
    // `mut_ref_future` is the view after the callback's mutable borrow ends.
    // Keep that borrow paired with the callback's result and ordered writes.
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

    pub(super) closed spec fn task(self) -> F {
        self.task
    }

    pub(super) closed spec fn epoch(self) -> InstanceId {
        self.epoch
    }

    pub(super) closed spec fn task_id(self) -> nat {
        self.task_id
    }

    pub(super) closed spec fn prefix(self) -> nat {
        self.prefix
    }

    pub(super) closed spec fn reads(self) -> Set<u64> {
        self.reads
    }

    pub(super) closed spec fn writes(self) -> Seq<(ObjId, V)> {
        self.writes
    }

    pub(super) closed spec fn result(self) -> R {
        self.result
    }
}

pub(super) struct Attempt<F, V, R> {
    pub(super) reads: HashSet<u64>,
    pub(super) writes: Vec<(ObjId, V)>,
    pub(super) result: R,
    pub(super) execution: Tracked<Execution<F, V, R>>,
}

impl<F, V, R> Attempt<F, V, R> {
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
        prefix: nat,
        store: StoreHandle<S, ReadWrite>,
    ) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>) {
        &&& self.wf()
        &&& self.execution@.invoked(store)
        &&& self.execution@.task() == task
        &&& self.execution@.epoch() == epoch
        &&& self.execution@.task_id() == task_id
        &&& self.execution@.prefix() == prefix
    }
}

#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub(super) async fn execute<
    S: CommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(store: Arc<StoreHandle<S, ReadWrite>>, task: F, ticket: Tracked<EpochPhase::tickets>) -> (out: (
    F,
    Attempt<F, S::Value, R>,
    Tracked<EpochPhase::tickets>,
))
    requires
        forall|view: &mut ReadView<S>| task.requires((view,)),
    ensures
        out.0 == task,
        out.1.wf(),
        out.1.execution@.invoked(*store),
        out.1.execution@.task() == task,
        out.1.execution@.epoch() == ticket@.instance_id(),
        out.1.execution@.task_id() == ticket@.element().0,
        out.1.execution@.prefix() == ticket@.element().1,
        out.2@ == ticket@,
{
    let mut view = ReadView { store: &store, reads: HashSet::new() };
    let output = task(&mut view);
    assert(exists|call: &mut ReadView<S>| #[trigger]
        task.ensures((call,), output) && call.reads@.is_empty() && mut_ref_future(call).reads@
            == view.reads@ && *call.store == *store);
    let ghost returned = output;
    let (result, writes) = output;
    let tracked execution = Execution {
        task,
        epoch: ticket@.instance_id(),
        task_id: ticket@.element().0,
        prefix: ticket@.element().1,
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
    (task, Attempt { reads: view.reads, writes, result, execution: Tracked(execution) }, ticket)
}

} // verus!
