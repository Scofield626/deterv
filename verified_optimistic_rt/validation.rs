//! Compare every read observation with the coordinator's current storage versions.
use crate::framework::spec::versions::head_version;
use crate::framework::store::{StoreHandle, Versioned, VersionedCommitStore};
use crate::framework::types::*;
use crate::framework::versioned_store::{ReadObservation, StoreVersions};
use vstd::prelude::*;

verus! {

pub(super) open spec fn read_objects(reads: Seq<ReadObservation>) -> ISet<ObjId> {
    ISet::new(
        |obj: ObjId| exists|i: int| 0 <= i < reads.len() && (#[trigger] reads[i]).object() == obj,
    )
}

pub(super) open spec fn observations_match(
    reads: Seq<ReadObservation>,
    versions: IMap<ObjId, SeqNum>,
) -> bool {
    forall|i: int|
        0 <= i < reads.len() ==> (#[trigger] reads[i]).version() == head_version(
            versions,
            reads[i].object(),
        )
}

pub(super) fn validate_reads<S: VersionedCommitStore>(
    store: &StoreHandle<S, Versioned>,
    reads: &Vec<ReadObservation>,
    Tracked(versions): Tracked<&StoreVersions>,
) -> (valid: bool)
    requires
        versions.store_id() == store.id(),
        versions@ == store.versions(),
    ensures
        valid == observations_match(reads@, versions@),
{
    for read in iter: reads.iter()
        invariant
            versions.store_id() == store.id(),
            versions@ == store.versions(),
            forall|j: int|
                0 <= j < iter.index() ==> (#[trigger] reads@[j]).version() == head_version(
                    versions@,
                    reads@[j].object(),
                ),
    {
        let current = store.version(read.key(), Tracked(versions));
        if !read.matches(current) {
            return false;
        }
    }
    true
}

} // verus!
