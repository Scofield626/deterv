//! Compare every read observation with the current storage versions.
use crate::framework::spec::versions::head_version;
use crate::framework::store::{StoreHandle, Versioned, VersionedCommitStore};
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

pub(super) open spec fn read_objects(reads: Seq<(ObjId, u64)>) -> ISet<ObjId> {
    ISet::new(|obj: ObjId| exists|i: int| 0 <= i < reads.len() && (#[trigger] reads[i]).0 == obj)
}

/// Every recorded read, including repeated and absent reads, observed its version in `versions`.
pub(super) open spec fn reads_match(
    reads: Seq<(ObjId, u64)>,
    versions: IMap<ObjId, SeqNum>,
) -> bool {
    forall|i: int|
        0 <= i < reads.len() ==> (#[trigger] reads[i]).1 == head_version(versions, reads[i].0).value
}

pub(super) fn validate_reads<S: VersionedCommitStore>(
    store: &StoreHandle<S, Versioned>,
    reads: &Vec<(ObjId, u64)>,
) -> (valid: bool)
    ensures
        valid == reads_match(reads@, store.versions()),
{
    for read in iter: reads.iter()
        invariant
            forall|j: int|
                0 <= j < iter.index() ==> (#[trigger] reads@[j]).1 == head_version(
                    store.versions(),
                    reads@[j].0,
                ).value,
    {
        if read.1 != store.version(&read.0) {
            return false;
        }
    }
    true
}

} // verus!
