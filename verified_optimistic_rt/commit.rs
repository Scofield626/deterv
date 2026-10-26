//! Apply one transaction's writes to the validator-owned epoch-local committed store.
//!
//! Writes keep their callback order, so the last write to an object wins.
//! Each written object's version advances once, even when the write sequence repeats it.
//! The contract connects these operations to the epoch's value and version invariants.
use super::speculation::layered;
use crate::framework::spec::task::apply_writes;
use crate::framework::spec::versions::advance_head;
use crate::framework::store::{write_data_objs, Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use std::collections::HashSet;
use vstd::prelude::*;
use vstd::std_specs::hash::*;

verus! {

broadcast use {group_hash_axioms, vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

/// Interpret the numeric IDs used by the runtime set as object IDs.
spec fn objects(keys: Set<u64>) -> ISet<ObjId> {
    ISet::new(|o: ObjId| keys.contains(o.id))
}

/// Each version entry records at least one write and at most one per committed transaction.
pub(super) open spec fn versions_bounded(versions: IMap<ObjId, SeqNum>, committed: int) -> bool {
    forall|o: ObjId| #[trigger]
        versions.contains_key(o) ==> 0 < versions[o].value - INITIAL_VERSION <= committed
}

/// Apply writes in order to `epoch_local_committed`, advancing each written object's version once.
/// Values read through the epoch-local committed store over `store` then reflect the writes.
/// `task_id` counts preceding commits and bounds versions to prevent overflow.
pub(super) fn commit_writes<S: OptimisticCommitStore>(
    Ghost(store): Ghost<StoreHandle<S, Optimistic>>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    task_id: TaskId,
    writes: Vec<(ObjId, S::Value)>,
    access: &mut HashSet<u64>,
)
    requires
        task_id < MAX_VERSION - INITIAL_VERSION,
        versions_bounded(old(epoch_local_committed).versions(), task_id as int),
        layered(store, *old(epoch_local_committed)),
    ensures
        store.layered_values(*epoch_local_committed) == apply_writes(
            store.layered_values(*old(epoch_local_committed)),
            writes@,
        ),
        epoch_local_committed.versions() == advance_head(
            old(epoch_local_committed).versions(),
            write_data_objs(writes@),
        ),
        versions_bounded(epoch_local_committed.versions(), task_id as int + 1),
        layered(store, *epoch_local_committed),
{
    let ghost before = *epoch_local_committed;
    let ghost write_seq = writes@;

    access.clear();
    for write in iter: writes.into_iter()
        invariant
            iter.seq() == write_seq,
            task_id < MAX_VERSION - INITIAL_VERSION,
            versions_bounded(before.versions(), task_id as int),
            layered(store, *epoch_local_committed),
            store.layered_values(*epoch_local_committed) == apply_writes(
                store.layered_values(before),
                write_seq.take(iter.index() as int),
            ),
            epoch_local_committed.versions() == advance_head(before.versions(), objects(access@)),
            objects(access@).subset_of(write_data_objs(write_seq)),
            forall|j: int| 0 <= j < iter.index() ==> access@.contains(#[trigger] write_seq[j].0.id),
    {
        let (object, value) = write;
        if access.insert(object.id) {
            epoch_local_committed.write_advance(task_id, object, value);
        } else {
            epoch_local_committed.write(task_id, object, value);
        }

        proof {
            // Relate the new write to the recursive definition of `apply_writes`.
            let k = iter.index() as int;
            assert(write_seq.take(k + 1).drop_last() =~= write_seq.take(k));
        }
    }
    proof {
        assert(objects(access@) =~= write_data_objs(write_seq));
    }
}

} // verus!
