#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Pair each storage read with its version under one read lock.
//! Only the coordinator can update versions; it holds the matching ghost authority.
//! Application and version advancement share one write lock.
use crate::framework::commit::{commit_effects, permits_match_invariants, CommittedEffects};
use crate::framework::permissions::{ObjInvariant, PermitList};
use crate::framework::spec::versions::{advance_head, head_version};
use crate::framework::store::{write_data_objs, CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::Loc;
use vstd::rwlock::{RwLock, RwLockPredicate};
use vstd::std_specs::hash::*;

verus! {

broadcast use {group_hash_axioms, vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

/// A non-owning snapshot of the version paired with one actual read.
/// Private fields prevent callers from relabeling an observation.
pub(super) struct Observation {
    object: ObjId,
    version: SeqNum,
    snapshot: Ghost<GhostVar<IMap<ObjId, SeqNum>>>,
}

impl Observation {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.version == head_version(self.snapshot@@, self.object)
    }

    pub(super) closed spec fn object(&self) -> ObjId {
        self.object
    }

    pub(super) closed spec fn version(&self) -> SeqNum {
        self.version
    }

    pub(super) closed spec fn authority_id(&self) -> Loc {
        self.snapshot@.id()
    }

    pub(super) fn key(&self) -> (object: ObjId)
        ensures
            object == self.object(),
    {
        self.object
    }
}

pub(super) open spec fn read_objects(reads: Seq<Observation>) -> ISet<ObjId> {
    ISet::new(
        |obj: ObjId| exists|i: int| 0 <= i < reads.len() && (#[trigger] reads[i]).object() == obj,
    )
}

pub(super) type VersionAuthority = GhostVarAuth<IMap<ObjId, SeqNum>>;

spec fn version_map(values: Map<u64, u64>) -> IMap<ObjId, SeqNum> {
    IMap::new(
        |obj: ObjId| values.contains_key(obj.id),
        |obj: ObjId| SeqNum { value: values[obj.id] },
    )
}

/// All reads must match, even when an object was read more than once.
pub(super) open spec fn observations_match(
    reads: Seq<Observation>,
    versions: IMap<ObjId, SeqNum>,
) -> bool {
    forall|i: int|
        0 <= i < reads.len() ==> (#[trigger] reads[i]).version() == head_version(
            versions,
            reads[i].object(),
        )
}

#[verifier::reject_recursive_types(S)]
struct Versions<S: CommitStore> {
    store: Arc<StoreHandle<S, ReadWrite>>,
    values: HashMap<u64, u64>,
    token: Tracked<GhostVar<IMap<ObjId, SeqNum>>>,
}

#[verifier::reject_recursive_types(S)]
struct VersionInvariant<S: CommitStore> {
    id: Loc,
    ghost store: Arc<StoreHandle<S, ReadWrite>>,
}

impl<S: CommitStore> RwLockPredicate<Versions<S>> for VersionInvariant<S> {
    closed spec fn inv(self, state: Versions<S>) -> bool {
        &&& *state.store == *self.store
        &&& state.token@.id() == self.id
        &&& state.token@@ == version_map(state.values@)
    }
}

#[verifier::reject_recursive_types(S)]
pub(super) struct ObservedStore<S: CommitStore> {
    versions: RwLock<Versions<S>, VersionInvariant<S>>,
}

impl<S: CommitStore> ObservedStore<S> {
    pub(super) closed spec fn handle(&self) -> StoreHandle<S, ReadWrite> {
        *self.versions.pred().store
    }

    pub(super) closed spec fn authority_id(&self) -> Loc {
        self.versions.pred().id
    }

    pub(super) fn new(store: Arc<StoreHandle<S, ReadWrite>>) -> (out: (
        Self,
        Tracked<VersionAuthority>,
    ))
        ensures
            out.0.handle() == *store,
            out.1@.id() == out.0.authority_id(),
            out.1@@ == IMap::<ObjId, SeqNum>::empty(),
    {
        let tracked (authority, token) = GhostVarAuth::new(IMap::<ObjId, SeqNum>::empty());
        let values = HashMap::new();
        assert(version_map(values@) =~= IMap::<ObjId, SeqNum>::empty());
        let state = Versions { store: store.clone(), values, token: Tracked(token) };
        let versions = RwLock::new(state, Ghost(VersionInvariant { id: authority.id(), store }));
        (Self { versions }, Tracked(authority))
    }

    /// The value and version are read while commits are excluded by the same lock.
    /// Faithful storage and no bypass mutation remain application assumptions.
    pub(super) fn read(&self, object: ObjId) -> (out: (Option<S::Value>, Observation))
        ensures
            out.1.object() == object,
            out.1.authority_id() == self.authority_id(),
    {
        let guard = self.versions.acquire_read();
        let state = guard.borrow();
        let value = state.store.read(&object);
        let version = match state.values.get(&object.id) {
            Some(version) => *version,
            None => INITIAL_VERSION,
        };
        let observation = Observation {
            object,
            version: SeqNum { value: version },
            snapshot: Ghost(state.token@),
        };
        guard.release_read();
        (value, observation)
    }

    pub(super) fn validate(
        &self,
        reads: &Vec<Observation>,
        Tracked(authority): Tracked<&VersionAuthority>,
    ) -> (valid: bool)
        requires
            authority.id() == self.authority_id(),
        ensures
            valid == observations_match(reads@, authority@),
    {
        let guard = self.versions.acquire_read();
        let state = guard.borrow();
        proof {
            authority.agree(state.token.borrow());
        }
        let mut valid = true;
        for read in iter: reads.iter()
            invariant
                state.token@@ == authority@,
                state.token@@ == version_map(state.values@),
                valid == (forall|j: int|
                    0 <= j < iter.index() ==> (#[trigger] reads@[j]).version() == head_version(
                        authority@,
                        reads@[j].object(),
                    )),
        {
            let current = match state.values.get(&read.object.id) {
                Some(version) => *version,
                None => INITIAL_VERSION,
            };
            if read.version.value != current {
                valid = false;
            }
        }
        guard.release_read();
        valid
    }

    /// Apply and advance under the write lock, using the coordinator's current permits.
    pub(super) fn commit_transaction(
        &self,
        task_id: u64,
        writes: &Vec<(ObjId, S::Value)>,
        access: &HashSet<u64>,
        Tracked(invariants): Tracked<&Seq<Arc<ObjInvariant>>>,
        permits: PermitList,
        Tracked(authority): Tracked<&mut VersionAuthority>,
    ) -> (out: CommittedEffects<S::Value>)
        requires
            old(authority).id() == self.authority_id(),
            permits.wf(),
            permits.no_overflow(),
            permits_match_invariants(*invariants, permits),
            write_data_objs(writes@).subset_of(permits.objs()),
            permits.objs() == super::objects(access@),
            permits.versions() == IMap::new(
                |obj: ObjId| access@.contains(obj.id),
                |obj: ObjId| head_version(old(authority)@, obj),
            ),
            forall|obj: ObjId| #[trigger]
                access@.contains(obj.id) ==> head_version(old(authority)@, obj).can_advance(),
        ensures
            authority.id() == old(authority).id(),
            authority@ == advance_head(old(authority)@, super::objects(access@)),
            out.permits().advanced_from(permits),
            out.matches(self.handle().id(), task_id, writes@),
            out.application().input_permits() == permits,
    {
        let (mut state, guard) = self.versions.acquire_write();
        proof {
            authority.agree(state.token.borrow());
        }
        let ghost before = authority@;
        let ghost prior = state.values@;
        let committed = commit_effects(&state.store, task_id, writes, Tracked(invariants), permits);
        let ghost mut updated: Set<u64> = Set::empty();
        for key in iter: access.iter()
            invariant
                iter.seq().unref().to_set() == access@,
                updated.subset_of(access@),
                forall|j: int|
                    0 <= j < iter.index() ==> updated.contains(#[trigger] *iter.seq()[j]),
                forall|j: int|
                    iter.index() <= j < iter.seq().len() ==> !updated.contains(
                        #[trigger] *iter.seq()[j],
                    ),
                version_map(prior) == before,
                forall|obj: ObjId| #[trigger]
                    access@.contains(obj.id) ==> head_version(before, obj).can_advance(),
                state.values@.dom() == prior.dom().union(updated),
                forall|key: u64| #[trigger]
                    state.values@.contains_key(key) ==> state.values@[key] == if updated.contains(
                        key,
                    ) {
                        head_version(before, ObjId { id: key }).value + 1
                    } else {
                        prior[key] as int
                    },
        {
            assert(access@.contains(*key));
            let object = ObjId { id: *key };
            assert(head_version(before, object).value < MAX_VERSION);
            let current = match state.values.get(key) {
                Some(version) => *version,
                None => INITIAL_VERSION,
            };
            assert(current == head_version(before, object).value);
            state.values.insert(*key, current + 1);
            proof {
                updated = updated.insert(*key);
            }
        }
        assert(updated =~= access@);
        assert(version_map(state.values@) =~= advance_head(before, super::objects(access@)));
        proof {
            authority.update(state.token.borrow_mut(), version_map(state.values@));
        }
        guard.release_write(state);
        committed
    }
}

} // verus!
