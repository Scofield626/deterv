#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Compare every read observation with the current storage versions.
use crate::framework::spec::versions::head_version;
use crate::framework::store::{StoreHandle, Versioned, VersionedCommitStore};
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

/// Every recorded read, including repeated and absent reads, observed its version in `versions`.
pub(super) open spec fn reads_match(
    reads: Seq<(ObjId, SeqNum)>,
    versions: IMap<ObjId, SeqNum>,
) -> bool {
    forall|i: int|
        0 <= i < reads.len() ==> (#[trigger] reads[i]).1 == head_version(versions, reads[i].0)
}

pub(super) fn validate_reads<S: VersionedCommitStore>(
    store: &mut StoreHandle<S, Versioned>,
    reads: &Vec<(ObjId, SeqNum)>,
) -> (valid: bool)
    ensures
        valid == reads_match(reads@, store.versions()),
        store.versions() == old(store).versions(),
        store.values() == old(store).values(),
{
    for read in iter: reads.iter()
        invariant
            store.versions() == old(store).versions(),
            store.values() == old(store).values(),
            forall|j: int|
                0 <= j < iter.index() ==> (#[trigger] reads@[j]).1 == head_version(
                    store.versions(),
                    reads@[j].0,
                ),
    {
        if read.1.value != store.version(&read.0).value {
            return false;
        }
    }
    true
}

} // verus!
