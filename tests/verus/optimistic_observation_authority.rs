//! Versioned storage rejects unversioned commits and fabricated observations.
#[path = "../../framework/mod.rs"]
pub mod framework;
use framework::permissions::PermitList;
use framework::store::{StoreHandle, VersionedCommitStore};
use framework::types::ObjId;
use vstd::prelude::*;

verus! {

#[cfg(reject_unversioned_commit)]
fn unversioned_commit<S: VersionedCommitStore + framework::store::CommitStore>(input: S) {
    let store = StoreHandle::new_versioned(input);
    let tracked invariants = Seq::tracked_empty();
    let permits = PermitList { len: 0, permits: Tracked(Seq::tracked_empty()) };
    let _ = framework::commit::commit_effects(
        &store,
        0,
        &Vec::new(),
        Tracked(&invariants),
        permits,
    );
}

#[cfg(reject_fabricated_observation)]
fn fabricated_observation() -> framework::versioned_store::ReadObservation {
    framework::versioned_store::ReadObservation {
        object: ObjId { id: 0 },
        version: framework::types::SeqNum { value: 2 },
    }
}

} // verus!
