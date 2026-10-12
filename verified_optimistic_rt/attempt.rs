#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Attempts retain the prefix of their read ticket; callback semantics remain trusted.
use super::phase::EpochPhase;
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::ObjId;
use std::collections::HashSet;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::std_specs::hash::*;

verus! {

broadcast use group_hash_axioms;

#[verifier::reject_recursive_types(S)]
pub struct ReadView<'a, S: CommitStore> {
    store: &'a StoreHandle<S, ReadWrite>,
    reads: HashSet<u64>,
}

impl<S: CommitStore> ReadView<'_, S> {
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

// Private construction prevents the coordinator from assigning a different execution prefix.
pub(super) tracked struct ReadPrefix {
    ghost log_prefix_len: nat,
}

pub(super) struct Attempt<V, R> {
    pub(super) reads: HashSet<u64>,
    pub(super) writes: Vec<(ObjId, V)>,
    pub(super) result: R,
    // The read ticket fixes this prefix for the duration of execution.
    pub(super) read_prefix: Tracked<ReadPrefix>,
}

impl<V, R> Attempt<V, R> {
    pub(super) closed spec fn log_prefix_len(self) -> nat {
        self.read_prefix@.log_prefix_len
    }
}

// Callback determinism and absence of bypass access remain application assumptions.
#[verifier::external_body]
fn invoke<S: CommitStore, R, F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>)>(
    task: &F,
    view: &mut ReadView<S>,
) -> (R, Vec<(ObjId, S::Value)>) {
    task(view)
}

pub(super) async fn execute<
    S: CommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(store: Arc<StoreHandle<S, ReadWrite>>, task: F, ticket: Tracked<EpochPhase::tickets>) -> (out: (
    F,
    Attempt<S::Value, R>,
    Tracked<EpochPhase::tickets>,
))
    ensures
        out.0 == task,
        out.1.log_prefix_len() == ticket@.element().1,
        out.2@ == ticket@,
{
    let mut view = ReadView { store: &store, reads: HashSet::new() };
    let (result, writes) = invoke(&task, &mut view);
    let tracked read_prefix = ReadPrefix { log_prefix_len: ticket@.element().1 };
    (task, Attempt { reads: view.reads, writes, result, read_prefix: Tracked(read_prefix) }, ticket)
}

} // verus!
