//! A foreign coordinator cannot validate or update the version map.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_optimistic_rt/store.rs"]
mod store;
use framework::permissions::{ObjInvariant, PermitList};
use framework::store::{CommitStore, ReadWrite, StoreHandle};
use framework::types::ObjId;
use std::collections::HashSet;
use std::sync::Arc;
use store::ObservedStore;
use vstd::prelude::*;

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms;

spec fn objects(keys: Set<u64>) -> ISet<ObjId> {
    ISet::new(|o: ObjId| keys.contains(o.id))
}

fn coordinator_identity<S: CommitStore>(handle: Arc<StoreHandle<S, ReadWrite>>) {
    let (store, Tracked(mut authority)) = ObservedStore::new(handle.clone());
    let (other, Tracked(foreign)) = ObservedStore::new(handle);
    #[cfg(reject_foreign_validation)]
    let valid = other.validate(&Vec::new(), Tracked(&authority));
    #[cfg(not(reject_foreign_validation))]
    let valid = store.validate(&Vec::new(), Tracked(&authority));
    assert(valid);
    let access = HashSet::new();
    assert(objects(access@) =~= ISet::<ObjId>::empty());
    let tracked invariants: Seq<Arc<ObjInvariant>> = Seq::tracked_empty();
    let permits = PermitList { len: 0, permits: Tracked(Seq::tracked_empty()) };
    assert(permits.objs() =~= objects(access@));
    assert(permits.versions() =~= IMap::new(
        |obj: ObjId| access@.contains(obj.id),
        |obj: ObjId| framework::spec::versions::head_version(authority@, obj),
    ));
    #[cfg(reject_foreign_commit)]
    let target = &other;
    #[cfg(not(reject_foreign_commit))]
    let target = &store;
    let _ = target.commit_transaction(
        0,
        &Vec::new(),
        &access,
        Tracked(&invariants),
        permits,
        Tracked(&mut authority),
    );
}

} // verus!
