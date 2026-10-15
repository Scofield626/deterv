//! A foreign coordinator cannot validate or commit through this storage handle.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_optimistic_rt/validation.rs"]
mod validation;
use framework::commit::commit_versioned_effects;
use framework::permissions::{ObjInvariant, PermitList};
use framework::store::{StoreHandle, VersionedCommitStore};
use framework::types::ObjId;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

fn coordinator_identity<S: VersionedCommitStore>(first: S, second: S) {
    let (mut store, Tracked(mut authority)) = StoreHandle::new_versioned(first);
    let (mut other, Tracked(foreign)) = StoreHandle::new_versioned(second);
    #[cfg(reject_foreign_validation)]
    let valid = validation::validate_reads(&other, &Vec::new(), Tracked(&authority));
    #[cfg(not(reject_foreign_validation))]
    let valid = validation::validate_reads(&store, &Vec::new(), Tracked(&authority));
    assert(valid);
    let access: Vec<ObjId> = Vec::new();
    let tracked invariants: Seq<Arc<ObjInvariant>> = Seq::tracked_empty();
    let permits = PermitList { len: 0, permits: Tracked(Seq::tracked_empty()) };
    assert(permits.objs() =~= access@.to_set().to_iset());
    assert(permits.versions() =~= IMap::new(
        |obj: ObjId| permits.objs().contains(obj),
        |obj: ObjId| framework::spec::versions::head_version(authority@, obj),
    ));
    #[cfg(reject_foreign_commit)]
    let target = &mut other;
    #[cfg(not(reject_foreign_commit))]
    let target = &mut store;
    let _ = commit_versioned_effects(
        target,
        0,
        &Vec::new(),
        &access,
        Tracked(&invariants),
        permits,
        Tracked(&mut authority),
    );
}

#[cfg(reject_unversioned_commit)]
fn unversioned_commit<S: VersionedCommitStore + framework::store::CommitStore>(input: S) {
    let (store, Tracked(authority)) = StoreHandle::new_versioned(input);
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
fn fabricated_observation(
    Ghost(store_id): Ghost<vstd::resource::Loc>,
) -> framework::versioned_store::ReadObservation {
    framework::versioned_store::ReadObservation {
        object: ObjId { id: 0 },
        version: framework::types::SeqNum { value: 2 },
        store_id: Ghost(store_id),
    }
}

} // verus!
