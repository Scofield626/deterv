//! Apply one transaction's writes to the validator-owned epoch-local committed store.
//!
//! Writes keep their callback order, so the last write to an object wins.
//! The contract connects these operations to the epoch's value invariant.
use crate::framework::spec::task::apply_writes;
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

/// Apply writes in order to `epoch_local_committed`.
/// Values read through the epoch-local committed store over `store` then reflect the writes.
pub(super) fn commit_writes<S: OptimisticCommitStore>(
    Ghost(store): Ghost<StoreHandle<S, Optimistic>>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    task_id: TaskId,
    writes: Vec<(ObjId, S::Value)>,
)
    ensures
        store.layered_values(*epoch_local_committed) == apply_writes(
            store.layered_values(*old(epoch_local_committed)),
            writes@,
        ),
{
    let ghost before = *epoch_local_committed;
    let ghost write_seq = writes@;

    for write in iter: writes.into_iter()
        invariant
            iter.seq() == write_seq,
            store.layered_values(*epoch_local_committed) == apply_writes(
                store.layered_values(before),
                write_seq.take(iter.index() as int),
            ),
    {
        let (object, value) = write;
        epoch_local_committed.write(task_id, object, value);

        proof {
            // Relate the new write to the recursive definition of `apply_writes`.
            let k = iter.index() as int;
            assert(write_seq.take(k + 1).drop_last() =~= write_seq.take(k));
        }
    }
}

} // verus!
