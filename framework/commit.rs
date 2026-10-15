//! Apply task writes and advance the permits that authorize them.
use super::permissions::*;
use super::spec::versions::{advance_head, head_version};
use super::store::{write_data_objs, CommitStore, ReadWrite, StoreHandle, StoreWitness};
use super::store::{Versioned, VersionedCommitStore};
use super::types::*;
use super::versioned_store::StoreVersions;
use std::sync::Arc;
use std::vec::Vec;
use vstd::invariant::{create_open_invariant_credit, open_atomic_invariant_in_proof};
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::seq::{group_seq_lemmas, Seq};

verus! {

/// Advanced permits whose application evidence must be checked before release.
#[verifier::reject_recursive_types(V)]
pub struct CommittedEffects<V> {
    permits: PermitList,
    witness: Tracked<StoreWitness<V>>,
}

impl<V> CommittedEffects<V> {
    pub closed spec fn permits(self) -> PermitList {
        self.permits
    }

    pub closed spec fn application(self) -> StoreWitness<V> {
        self.witness@
    }

    pub open spec fn matches(self, store_id: Loc, task_id: u64, writes: Seq<(ObjId, V)>) -> bool {
        &&& self.application().matches(store_id, task_id, writes)
        &&& self.permits().advanced_from(self.application().input_permits())
    }

    /// Consume this commit only for the intended store, task, and ordered writes.
    pub fn release(
        self,
        Ghost(store_id): Ghost<Loc>,
        Ghost(task_id): Ghost<u64>,
        Ghost(writes): Ghost<Seq<(ObjId, V)>>,
    ) -> (out: (PermitList, Tracked<StoreWitness<V>>))
        requires
            self.matches(store_id, task_id, writes),
        ensures
            out.0 == self.permits(),
            out.1@ == self.application(),
    {
        (self.permits, self.witness)
    }
}

/// Apply the task's writes, then advance every held permit by one version.
///
/// The caller must hold a permit for every written object.
/// Returned permits preserve their order, object identities, and authority identities.
/// Each object advances separately; the task's commit is not one atomic operation.
/// The storage implementation supplies trusted evidence for uniquely keyed writes.
pub fn commit_effects<S: CommitStore>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(invariants): Tracked<&Seq<Arc<ObjInvariant>>>,
    permits: PermitList,
) -> (result: CommittedEffects<S::Value>)
    requires
        permits.wf(),
        write_data_objs(writes@).subset_of(permits.objs()),
        permits.no_overflow(),
        permits_match_invariants(*invariants, permits),
    ensures
        result.permits().advanced_from(permits),
        result.matches(store.id(), task_id, writes@),
        // Preserve the exact input permits already recorded by the storage witness.
        result.application().input_permits() == permits,
        // The witness describes values for keys written exactly once.
        forall|i: int|
            #![trigger writes@[i]]
            0 <= i < writes.len() && (forall|j: int|
                0 <= j < writes.len() && #[trigger] writes@[j].0 == writes@[i].0 ==> j == i)
                ==> result.application().store_map().contains_key(writes@[i].0)
                && result.application().store_map()[writes@[i].0] == writes@[i].1,
{
    let witness = store.apply(task_id, writes, Tracked(&permits));
    let advanced = commit_effects_ghost(Tracked(invariants), permits);
    CommittedEffects { permits: advanced, witness }
}

/// Apply a validated invocation, advancing storage versions and the same object permits.
pub fn commit_versioned_effects<S: VersionedCommitStore>(
    store: &mut StoreHandle<S, Versioned>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    access: &Vec<ObjId>,
    Tracked(invariants): Tracked<&Seq<Arc<ObjInvariant>>>,
    permits: PermitList,
    Tracked(versions): Tracked<&mut StoreVersions>,
) -> (result: CommittedEffects<S::Value>)
    requires
        old(versions).store_id() == old(store).id(),
        old(versions)@ == old(store).versions(),
        permits.wf(),
        permits.no_overflow(),
        permits_match_invariants(*invariants, permits),
        write_data_objs(writes@).subset_of(permits.objs()),
        access@.no_duplicates(),
        access@.to_set().to_iset() == permits.objs(),
        permits.versions() == IMap::new(
            |obj: ObjId| permits.objs().contains(obj),
            |obj: ObjId| head_version(old(versions)@, obj),
        ),
    ensures
        store.id() == old(store).id(),
        store.versions() == versions@,
        versions.store_id() == old(versions).store_id(),
        versions@ == advance_head(old(versions)@, permits.objs()),
        result.permits().advanced_from(permits),
        result.matches(store.id(), task_id, writes@),
        result.application().input_permits() == permits,
{
    let witness = store.apply_versioned(
        task_id,
        writes,
        access,
        Tracked(&permits),
        Tracked(versions),
    );
    let advanced = commit_effects_ghost(Tracked(invariants), permits);
    CommittedEffects { permits: advanced, witness }
}

/// One invariant per permit, aligned positionally.
pub open spec fn permit_seq_matches_invariants(
    invariants: Seq<Arc<ObjInvariant>>,
    permits: Seq<Permit>,
) -> bool {
    &&& invariants.len() == permits.len()
    &&& forall|i: int|
        #![trigger permits[i].obj]
        0 <= i < invariants.len() ==> permits[i].obj == invariants[i].constant().0
            && permits[i].auth_id == invariants[i].constant().1
}

/// One invariant per permit, aligned positionally.
pub open spec fn permits_match_invariants(
    invariants: Seq<Arc<ObjInvariant>>,
    permits: PermitList,
) -> bool {
    permit_seq_matches_invariants(invariants, permits.view())
}

/// Advance one object's committed version.
///
/// This is `exec` only in the Verus sense: it allocates the invariant-opening
/// credit internally, while the state transition itself is ghost.
pub fn commit_one(
    Tracked(inv): Tracked<&ObjInvariant>,
    Tracked(permit): Tracked<Permit>,
) -> (result: Tracked<Permit>)
    requires
        permit.wf(),
        permit.obj == inv.constant().0,
        permit.auth_id == inv.constant().1,
        permit.version().value < MAX_VERSION,
    ensures
        result@.wf(),
        result@.obj == permit.obj,
        result@.auth_id == permit.auth_id,
        result@.version() == permit.version().next_spec(),
        super::gsm::ObjectVersion::State::advance(permit.state(), result@.state()),
{
    let Tracked(credit) = create_open_invariant_credit();
    let tracked Permit { obj, auth_id, token } = permit;
    let tracked mut token = token;
    proof {
        open_atomic_invariant_in_proof!(credit => inv => inner => {
            inner.instance.advance(&mut inner.auth, &mut token);
        });
    }
    Tracked(Permit { obj, auth_id, token })
}

/// Advance every permit independently, one invariant per object.
pub fn commit_effects_ghost(
    Tracked(invariants): Tracked<&Seq<Arc<ObjInvariant>>>,
    permits: PermitList,
) -> (result: PermitList)
    requires
        permits.wf(),
        permits.no_overflow(),
        permits_match_invariants(*invariants, permits),
    ensures
        result.advanced_from(permits),
{
    broadcast use group_seq_lemmas;

    let ghost prior = permits;
    let PermitList { len, permits: Tracked(mut tokens) } = permits;
    let mut i = 0;
    while i < len
        invariant
            i <= len,
            len == prior.len,
            prior.wf(),
            prior.no_overflow(),
            permits_match_invariants(*invariants, prior),
            tokens.len() == len,
            // The processed prefix has advanced; the remaining suffix is unchanged.
            forall|k: int|
                #![auto]
                0 <= k < i ==> tokens[k].wf() && tokens[k].obj == prior.view()[k].obj
                    && tokens[k].auth_id == prior.view()[k].auth_id && tokens[k].version()
                    == prior.view()[k].version().next_spec(),
            forall|k: int| #![auto] i <= k < len ==> tokens[k] == prior.view()[k],
        decreases len - i,
    {
        proof {
            assert(prior.view()[i as int].obj == invariants[i as int].constant().0);
        }
        let tracked inv = invariants.tracked_borrow(i as int);
        let tracked permit = tokens.tracked_remove(i as int);
        let Tracked(advanced) = commit_one(Tracked(inv), Tracked(permit));
        proof {
            tokens.tracked_insert(i as int, advanced);
        }
        i += 1;
    }

    let advanced = PermitList { len, permits: Tracked(tokens) };
    proof {
        lemma_advanced_versions_correspondence(prior.view(), advanced.view());
    }
    advanced
}

} // verus!
