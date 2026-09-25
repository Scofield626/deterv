// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Concurrent `commit_effects` boundary built from per-object invariants.
use super::concurrent_ghost::*;
use super::store::{write_data_objs, CommitStore, ReadWrite, StoreHandle, StoreWitness};
use super::types::*;
use std::sync::Arc;
use std::vec::Vec;
use vstd::invariant::{
    create_open_invariant_credit, open_atomic_invariant_in_proof, OpenInvariantCredit,
};
use vstd::prelude::*;
use vstd::seq::{group_seq_axioms, Seq};

verus! {

/// One invariant per access permit, aligned positionally.
pub open spec fn access_permit_seq_matches_invariants(
    invariants: Seq<Arc<ObjInvariant>>,
    permits: Seq<AccessPermit>,
) -> bool {
    &&& invariants.len() == permits.len()
    &&& forall|i: int|
        #![trigger permits[i].obj]
        0 <= i < invariants.len() ==> permits[i].obj == invariants[i].constant().0
            && permits[i].auth_id == invariants[i].constant().1
}

/// One invariant per access permit, aligned positionally.
pub open spec fn access_permits_match_invariants(
    invariants: Seq<Arc<ObjInvariant>>,
    permits: AccessPermitList,
) -> bool {
    access_permit_seq_matches_invariants(invariants, permits.view())
}

/// Advance one object's committed version.
///
/// This is `exec` only in the Verus sense: it allocates the invariant-opening
/// credit internally, while the state transition itself is ghost.
pub fn commit_one(
    Tracked(inv): Tracked<&ObjInvariant>,
    Tracked(access_permit): Tracked<AccessPermit>,
) -> (result: Tracked<AccessPermit>)
    requires
        access_permit.wf(),
        access_permit.obj == inv.constant().0,
        access_permit.auth_id == inv.constant().1,
        access_permit.version().value < MAX_VERSION,
    ensures
        result@.wf(),
        result@.obj == access_permit.obj,
        result@.auth_id == access_permit.auth_id,
        result@.version() == access_permit.version().next_spec(),
{
    let Tracked(credit) = create_open_invariant_credit();
    let tracked AccessPermit { obj, auth_id, ghost_var } = access_permit;
    let tracked mut ghost_var = ghost_var;
    proof {
        open_atomic_invariant_in_proof!(credit => inv => inner => {
            inner.auth.agree(&ghost_var);
            inner.auth.update(&mut ghost_var, ghost_var@.next_spec());
        });
    }
    Tracked(AccessPermit { obj, auth_id, ghost_var })
}

/// Any two access permits for the same object authority carry the same version.
///
/// Proven by a single open of the object's `ObjInvariant` plus two `agree`s
/// against the in-invariant authority (the same open/agree shape `commit_one`
/// uses): both permits agree with the live authority, hence with each other. The
/// conclusion constrains the persistent parameters, so it survives the invariant
/// close.
///
/// This lets a shutdown harvest treat the terminal `AccessPermit` it holds for
/// `obj` as `obj`'s authoritative committed version: any other witness of that
/// authority reports the same version. The open credit is supplied by the (exec)
/// caller via `create_open_invariant_credit()`, as in `commit_one`.
pub proof fn lemma_permits_agree_on_authority(
    tracked credit: OpenInvariantCredit,
    tracked inv: &ObjInvariant,
    tracked permit_a: &AccessPermit,
    tracked permit_b: &AccessPermit,
)
    requires
        permit_a.wf(),
        permit_b.wf(),
        permit_a.auth_id == inv.constant().1,
        permit_b.auth_id == inv.constant().1,
    ensures
        permit_a.version() == permit_b.version(),
    opens_invariants any
{
    open_atomic_invariant_in_proof!(credit => inv => inner => {
        // inner satisfies ObjVersionPred: inner.auth.id() == inv.constant().1.
        inner.auth.agree(&permit_a.ghost_var);
        inner.auth.agree(&permit_b.ghost_var);
        // inner.auth@ == permit_a.ghost_var@ and == permit_b.ghost_var@, so the
        // two ghost vars agree; this is a fact about the persistent params.
    });
}

/// Advance every access permit independently, one invariant per object.
pub fn commit_effects_concurrent_ghost(
    Tracked(invariants): Tracked<Seq<Arc<ObjInvariant>>>,
    permits: AccessPermitList,
) -> (result: AccessPermitList)
    requires
        permits.wf(),
        permits.no_overflow(),
        access_permits_match_invariants(invariants, permits),
    ensures
        result.wf(),
        result.len == permits.len,
        result.objs() == permits.objs(),
        forall|i: int|
            #![auto]
            0 <= i < result.view().len() ==> result.view()[i].obj == permits.view()[i].obj
                && result.view()[i].auth_id == permits.view()[i].auth_id
                && result.view()[i].version() == permits.view()[i].version().next_spec(),
        forall|obj: ObjId|
            #![auto]
            permits.objs().contains(obj) ==> result.versions().contains_key(obj)
                && result.versions()[obj] == permits.versions()[obj].next_spec(),
{
    broadcast use group_seq_axioms;

    let old_len = permits.len;
    let ghost old_view = permits.view();

    let tracked mut invs = invariants;
    let AccessPermitList { len: _, permits: Tracked(mut permit_seq) } = permits;
    let tracked mut advanced_seq: Seq<AccessPermit> = Seq::<AccessPermit>::tracked_empty();

    let mut i: usize = 0;
    while i < old_len
        invariant
            i <= old_len,
            old_len == old_view.len(),
            invs.len() == old_len - i,
            permit_seq.len() == old_len - i,
            advanced_seq.len() == i,
            // Remaining input corresponds to old_view[i..].
            forall|k: int|
                #![auto]
                0 <= k < permit_seq.len() ==> permit_seq[k] == old_view[i as int + k],
            // Invariants remain positionally aligned with remaining permits.
            forall|k: int|
                #![auto]
                0 <= k < invs.len() ==> permit_seq[k].obj == invs[k].constant().0
                    && permit_seq[k].auth_id == invs[k].constant().1,
            // Input well-formedness, no-overflow, and uniqueness (facts of old_view).
            forall|k: int|
                #![auto]
                0 <= k < old_view.len() ==> old_view[k].wf() && old_view[k].version().value
                    < MAX_VERSION,
            forall|a: int, b: int|
                #![auto]
                0 <= a < b < old_view.len() ==> old_view[a].obj != old_view[b].obj,
            // advanced_seq[k] is old_view[k]'s committed successor for 0 <= k < i.
            forall|k: int|
                #![auto]
                0 <= k < advanced_seq.len() ==> advanced_seq[k].obj == old_view[k].obj
                    && advanced_seq[k].wf() && advanced_seq[k].auth_id == old_view[k].auth_id
                    && advanced_seq[k].version() == old_view[k].version().next_spec(),
        decreases old_len - i,
    {
        let tracked head_inv = invs.tracked_remove(0);
        let tracked head_permit = permit_seq.tracked_remove(0);
        let Tracked(advanced_last) = commit_one(Tracked(&head_inv), Tracked(head_permit));
        proof {
            advanced_seq.tracked_push(advanced_last);
        }
        i += 1;
    }

    let advanced = AccessPermitList { len: old_len, permits: Tracked(advanced_seq) };

    proof {
        // After the loop advanced.view() has length old_len and matches old_view pointwise
        // under `advance`. Derive the objs/versions map correspondence from that.
        lemma_advanced_versions_correspondence(old_view, advanced.view());
    }

    advanced
}

/// Given two equal-length permit sequences where each `advanced[k]` is the
/// `commit_one`-successor of `old[k]`, the object sets match and the versions
/// map of `advanced` is the versions map of `old` with every entry advanced.
proof fn lemma_advanced_versions_correspondence(
    old_view: Seq<AccessPermit>,
    advanced_view: Seq<AccessPermit>,
)
    requires
        old_view.len() == advanced_view.len(),
        forall|k: int|
            #![auto]
            0 <= k < old_view.len() ==> old_view[k].wf() && old_view[k].version().value
                < MAX_VERSION,
        forall|a: int, b: int|
            #![auto]
            0 <= a < b < old_view.len() ==> old_view[a].obj != old_view[b].obj,
        forall|k: int|
            #![auto]
            0 <= k < advanced_view.len() ==> advanced_view[k].obj == old_view[k].obj
                && advanced_view[k].version() == old_view[k].version().next_spec(),
    ensures
        access_permit_objs(advanced_view) == access_permit_objs(old_view),
        forall|obj: ObjId|
            #![auto]
            access_permit_objs(old_view).contains(obj) ==> access_permit_versions(
                advanced_view,
            ).contains_key(obj) && access_permit_versions(advanced_view)[obj]
                == access_permit_versions(old_view)[obj].next_spec(),
    decreases old_view.len(),
{
    broadcast use group_seq_axioms;

    if old_view.len() == 0 {
        assert(access_permit_objs(advanced_view) =~= access_permit_objs(old_view));
    } else {
        let old_prefix = old_view.take(old_view.len() - 1);
        let adv_prefix = advanced_view.take(advanced_view.len() - 1);
        let old_last = old_view[old_view.len() - 1];
        let adv_last = advanced_view[advanced_view.len() - 1];

        assert(old_view == old_prefix.push(old_last));
        assert(advanced_view == adv_prefix.push(adv_last));
        assert forall|k: int| #![auto] 0 <= k < old_prefix.len() implies old_prefix[k]
            == old_view[k] by {}
        assert forall|k: int| #![auto] 0 <= k < adv_prefix.len() implies adv_prefix[k]
            == advanced_view[k] by {}

        lemma_advanced_versions_correspondence(old_prefix, adv_prefix);
        lemma_access_permit_versions_push(old_prefix, old_last);
        lemma_access_permit_versions_push(adv_prefix, adv_last);

        // Object-set equality after adding the common obj.
        assert(adv_last.obj == old_last.obj);
        assert forall|obj: ObjId|
            #![auto]
            access_permit_objs(advanced_view).contains(obj) == access_permit_objs(
                old_view,
            ).contains(obj) by {
            if access_permit_objs(advanced_view).contains(obj) {
                let k = choose|k: int|
                    0 <= k < advanced_view.len() && #[trigger] advanced_view[k].obj == obj;
                assert(old_view[k].obj == obj);
            } else if access_permit_objs(old_view).contains(obj) {
                let k = choose|k: int| 0 <= k < old_view.len() && #[trigger] old_view[k].obj == obj;
                assert(advanced_view[k].obj == obj);
            }
        }
        assert(access_permit_objs(advanced_view) =~= access_permit_objs(old_view));

        // old_prefix's objs sit inside the recursive hypothesis.
        let old_prefix_objs = access_permit_objs(old_prefix);
        assert forall|obj: ObjId|
            #![auto]
            access_permit_objs(old_view).contains(obj) implies access_permit_versions(
            advanced_view,
        ).contains_key(obj) && access_permit_versions(advanced_view)[obj] == access_permit_versions(
            old_view,
        )[obj].next_spec() by {
            if obj == old_last.obj {
                // Fresh insert on both sides writes `old_last.version().next_spec()`.
            } else {
                // The prefix case: object was in old_prefix and advanced_prefix.
                let k = choose|k: int| 0 <= k < old_view.len() && #[trigger] old_view[k].obj == obj;
                assert(k < old_prefix.len()) by {
                    if k == old_view.len() - 1 {
                        assert(old_view[k].obj == old_last.obj);
                    }
                }
                assert(old_prefix[k].obj == obj);
                assert(old_prefix_objs.contains(obj));
            }
        }
    }
}

/// Concurrent runtime + ghost commit step.
///
/// Returns the advanced access permits (version refinement) together with a
/// [`StoreWitness`] attesting that the physical store now holds the written
/// values (value refinement). The witness can only originate from
/// `store.apply`, so removing the physical write breaks the postcondition —
/// the store is no longer decoupled from the proof.
pub fn commit_effects_concurrent<S: CommitStore>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(invariants): Tracked<Seq<Arc<ObjInvariant>>>,
    permits: AccessPermitList,
) -> (result: (AccessPermitList, Tracked<StoreWitness<S::Value>>))
    requires
        permits.wf(),
        write_data_objs(writes@).subset_of(permits.objs()),
        permits.no_overflow(),
        access_permits_match_invariants(invariants, permits),
    ensures
        result.0.wf(),
        result.0.len == permits.len,
        result.0.objs() == permits.objs(),
        forall|i: int|
            #![auto]
            0 <= i < result.0.view().len() ==> result.0.view()[i].obj == permits.view()[i].obj
                && result.0.view()[i].auth_id == permits.view()[i].auth_id
                && result.0.view()[i].version() == permits.view()[i].version().next_spec(),
        forall|obj: ObjId|
            #![auto]
            permits.objs().contains(obj) ==> result.0.versions().contains_key(obj)
                && result.0.versions()[obj] == permits.versions()[obj].next_spec(),
        // Value coupling: the store reflects the applied writes (claim stated
        // per uniquely-keyed write; see `StoreHandle::apply` on duplicates).
        forall|i: int|
            #![trigger writes@[i]]
            0 <= i < writes.len() && (forall|j: int|
                0 <= j < writes.len() && #[trigger] writes@[j].0 == writes@[i].0 ==> j == i)
                ==> result.1@.store_map().contains_key(writes@[i].0)
                && result.1@.store_map()[writes@[i].0] == writes@[i].1,
{
    let witness = store.apply(task_id, writes);
    let advanced = commit_effects_concurrent_ghost(Tracked(invariants), permits);
    (advanced, witness)
}

} // verus!
