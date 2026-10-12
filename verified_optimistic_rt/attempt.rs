#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! One execution attempt for one transaction, within an epoch of multiple transactions.
//! Initial speculation creates one attempt per transaction; each retry creates a fresh attempt.
//! The coordinator validates the attempt's reads before accepting its writes and result.
//! Read tickets keep `log_prefix_len` fixed during execution; callback semantics remain trusted.
use super::phase::EpochPhase;
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::ObjId;
use std::collections::HashSet;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::std_specs::hash::*;

verus! {

broadcast use group_hash_axioms;

/// Read access for one callback invocation, with a fresh set of accessed object IDs.
/// The set includes absent objects and records repeated reads only once.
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

/// Proof-only record of how many transactions were committed when this attempt ran.
// Private construction prevents the coordinator from assigning a different `log_prefix_len`.
pub(super) tracked struct ReadPrefix {
    ghost log_prefix_len: nat,
}

/// Output of one callback invocation; writes are buffered until the coordinator accepts it.
/// A retry replaces this entire value, including its reads, writes, and result.
pub(super) struct Attempt<V, R> {
    pub(super) reads: HashSet<u64>,
    pub(super) writes: Vec<(ObjId, V)>,
    pub(super) result: R,
    // The read ticket fixes `log_prefix_len` for the duration of execution.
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

/// Run one initial or retry attempt with its own read metadata.
/// Return the task for possible retry and the ticket for retirement after the coordinator joins.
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
