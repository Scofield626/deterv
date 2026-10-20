#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Apply one transaction's writes while the coordinator owns storage exclusively.
//!
//! Writes keep their callback order, so the last write to an object wins.
//! Each written object's version advances once, even when the write sequence repeats it.
//! The contract connects these operations to the epoch's value and version invariants.
use crate::framework::spec::versions::advance_head;
use crate::framework::store::{
    apply_writes, write_data_objs, StoreHandle, Versioned, VersionedCommitStore,
};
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

/// Objects without version entries retain their values from `initial`.
/// Commits can change other objects; for example, writing x leaves an unwritten y unchanged.
pub(super) open spec fn unwritten<S: VersionedCommitStore>(
    store: StoreHandle<S, Versioned>,
    initial: StoreHandle<S, Versioned>,
) -> bool {
    forall|o: ObjId|
        !#[trigger] store.versions().contains_key(o) ==> store.values().get(o)
            == initial.values().get(o)
}

/// Apply writes in order and advance each written object's version once.
/// `task_id` counts preceding commits and bounds versions to prevent overflow.
/// Clear and reuse the caller's object set to avoid allocating one for every transaction.
pub(super) fn commit_writes<S: VersionedCommitStore>(
    store: &mut StoreHandle<S, Versioned>,
    task_id: TaskId,
    writes: Vec<(ObjId, S::Value)>,
    access: &mut HashSet<u64>,
)
    requires
        task_id < MAX_VERSION - INITIAL_VERSION,
        versions_bounded(old(store).versions(), task_id as int),
    ensures
        store.values() == apply_writes(old(store).values(), writes@),
        store.versions() == advance_head(old(store).versions(), write_data_objs(writes@)),
        versions_bounded(store.versions(), task_id as int + 1),
        unwritten(*store, *old(store)),
{
    // Snapshot the input for the proof of each applied prefix.
    let ghost before = *store;
    let ghost write_seq = writes@;

    access.clear();
    for write in iter: writes.into_iter()
        invariant
            iter.seq() == write_seq,
            task_id < MAX_VERSION - INITIAL_VERSION,
            versions_bounded(before.versions(), task_id as int),
            unwritten(*store, before),
            store.values() == apply_writes(before.values(), write_seq.take(iter.index() as int)),
            store.versions() == advance_head(before.versions(), objects(access@)),
            objects(access@).subset_of(write_data_objs(write_seq)),
            forall|j: int| 0 <= j < iter.index() ==> access@.contains(#[trigger] write_seq[j].0.id),
    {
        let (object, value) = write;
        if access.insert(object.id) {
            store.write_advance(task_id, object, value);
        } else {
            store.write(task_id, object, value);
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
