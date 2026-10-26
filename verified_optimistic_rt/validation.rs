//! Check a read set against the epoch-local committed store.
//!
//! A read is stale exactly when an earlier commit in this epoch wrote its object.
//! Repeated reads are checked separately; an absent object is stale only once a commit writes it.
//! The validator retries a stale invocation before applying its writes.
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

/// No read, including repeated and absent reads, names an object in `written`.
pub(super) open spec fn reads_unwritten<V>(reads: Seq<ObjId>, written: IMap<ObjId, V>) -> bool {
    forall|i: int| 0 <= i < reads.len() ==> !written.contains_key(#[trigger] reads[i])
}

/// Check the full read sequence, stopping at the first stale read.
pub(super) fn validate_reads<S: OptimisticCommitStore>(
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    reads: &Vec<ObjId>,
) -> (valid: bool)
    ensures
        valid == reads_unwritten(reads@, epoch_local_committed.values()),
        epoch_local_committed.values() == old(epoch_local_committed).values(),
{
    for object in iter: reads.iter()
        invariant
            epoch_local_committed.values() == old(epoch_local_committed).values(),
            forall|j: int|
                0 <= j < iter.index() ==> !epoch_local_committed.values().contains_key(
                    #[trigger] reads@[j],
                ),
    {
        if epoch_local_committed.contains(object) {
            return false;
        }
    }
    true
}

} // verus!
