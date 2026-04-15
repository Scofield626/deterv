// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Concurrent `commit_effects` boundary built from per-object invariants.
use super::concurrent_ghost::*;
use super::store::{CommitStore, ReadWrite, StoreHandle};
use super::types::*;
use std::vec::Vec;
use vstd::invariant::{create_open_invariant_credit, open_atomic_invariant_in_proof};
use vstd::prelude::*;
use vstd::seq::{group_seq_axioms, Seq};

verus! {

/// One invariant per write permit, aligned positionally.
pub open spec fn write_permit_seq_matches_invariants(
    invariants: Seq<ObjInvariant>,
    permits: Seq<WritePermit>,
) -> bool {
    &&& invariants.len() == permits.len()
    &&& forall|i: int|
        #![auto]
        0 <= i < invariants.len() ==> permits[i].obj == invariants[i].constant().0
            && permits[i].auth_id == invariants[i].constant().1
}

/// One invariant per write permit, aligned positionally.
pub open spec fn write_permits_match_invariants(
    invariants: Seq<ObjInvariant>,
    permits: WritePermitList,
) -> bool {
    write_permit_seq_matches_invariants(invariants, permits.view())
}

pub open spec fn prefix_write_permits(permits: Seq<WritePermit>) -> Seq<WritePermit>
    recommends
        permits.len() > 0,
{
    permits.take(permits.len() - 1)
}

proof fn lemma_prefix_inputs(invariants: Seq<ObjInvariant>, permits: WritePermitList)
    requires
        permits.wf(),
        permits.no_overflow(),
        write_permits_match_invariants(invariants, permits),
        permits.len > 0,
    ensures
        forall|i: int|
            #![auto]
            0 <= i < prefix_write_permits(permits.view()).len() ==> prefix_write_permits(
                permits.view(),
            )[i].wf(),
        forall|i: int, j: int|
            #![auto]
            0 <= i < j < prefix_write_permits(permits.view()).len() ==> prefix_write_permits(
                permits.view(),
            )[i].obj != prefix_write_permits(permits.view())[j].obj,
        forall|i: int|
            #![auto]
            0 <= i < prefix_write_permits(permits.view()).len() ==> prefix_write_permits(
                permits.view(),
            )[i].version().value < MAX_VERSION,
        write_permit_seq_matches_invariants(
            invariants.take(invariants.len() - 1),
            prefix_write_permits(permits.view()),
        ),
{
    let prefix = prefix_write_permits(permits.view());

    assert forall|i: int| #![auto] 0 <= i < prefix.len() implies prefix[i].wf() by {
        assert(prefix[i] == permits.view()[i]);
    }

    assert forall|i: int, j: int| #![auto] 0 <= i < j < prefix.len() implies prefix[i].obj
        != prefix[j].obj by {
        assert(prefix[i] == permits.view()[i]);
        assert(prefix[j] == permits.view()[j]);
    }

    assert forall|i: int| #![auto] 0 <= i < prefix.len() implies prefix[i].version().value
        < MAX_VERSION by {
        assert(prefix[i] == permits.view()[i]);
    }

    assert(write_permit_seq_matches_invariants(invariants.take(invariants.len() - 1), prefix)) by {
        assert forall|i: int|
            #![auto]
            0 <= i < invariants.take(invariants.len() - 1).len() implies prefix[i].obj
            == invariants.take(invariants.len() - 1)[i].constant().0 && prefix[i].auth_id
            == invariants.take(invariants.len() - 1)[i].constant().1 by {
            assert(prefix[i] == permits.view()[i]);
            assert(invariants.take(invariants.len() - 1)[i] == invariants[i]);
        }
    }
}

proof fn lemma_reassemble_commit_step(
    old_view: Seq<WritePermit>,
    advanced_prefix_view: Seq<WritePermit>,
    advanced_last: WritePermit,
    advanced: WritePermitList,
)
    requires
        old_view.len() > 0,
        forall|i: int| #![auto] 0 <= i < old_view.len() ==> old_view[i].wf(),
        forall|i: int, j: int|
            #![auto]
            0 <= i < j < old_view.len() ==> old_view[i].obj != old_view[j].obj,
        forall|i: int|
            #![auto]
            0 <= i < advanced_prefix_view.len() ==> advanced_prefix_view[i].wf(),
        forall|i: int, j: int|
            #![auto]
            0 <= i < j < advanced_prefix_view.len() ==> advanced_prefix_view[i].obj
                != advanced_prefix_view[j].obj,
        advanced_prefix_view.len() == prefix_write_permits(old_view).len(),
        write_permit_objs(advanced_prefix_view) == write_permit_objs(
            prefix_write_permits(old_view),
        ),
        forall|i: int|
            #![auto]
            0 <= i < advanced_prefix_view.len() ==> advanced_prefix_view[i].obj
                == prefix_write_permits(old_view)[i].obj && advanced_prefix_view[i].auth_id
                == prefix_write_permits(old_view)[i].auth_id && advanced_prefix_view[i].version()
                == prefix_write_permits(old_view)[i].version().next_spec(),
        forall|obj: ObjId| #[trigger]
            write_permit_objs(prefix_write_permits(old_view)).contains(obj)
                ==> write_permit_versions(advanced_prefix_view).contains_key(obj)
                && write_permit_versions(advanced_prefix_view)[obj] == write_permit_versions(
                prefix_write_permits(old_view),
            )[obj].next_spec(),
        advanced_last.wf(),
        advanced_last.obj == old_view[old_view.len() - 1].obj,
        advanced_last.auth_id == old_view[old_view.len() - 1].auth_id,
        advanced_last.version() == old_view[old_view.len() - 1].version().next_spec(),
        advanced.view() == advanced_prefix_view.push(advanced_last),
        advanced.len == old_view.len(),
    ensures
        advanced.wf(),
        advanced.objs() == write_permit_objs(old_view),
        forall|i: int|
            #![auto]
            0 <= i < advanced.view().len() ==> advanced.view()[i].obj == old_view[i].obj
                && advanced.view()[i].auth_id == old_view[i].auth_id && advanced.view()[i].version()
                == old_view[i].version().next_spec(),
        forall|obj: ObjId|
            #![auto]
            write_permit_objs(old_view).contains(obj) ==> advanced.versions().contains_key(obj)
                && advanced.versions()[obj] == write_permit_versions(old_view)[obj].next_spec(),
{
    let prefix_view = prefix_write_permits(old_view);
    let ghost prefix_objs = write_permit_objs(prefix_view);
    let ghost old_objs = write_permit_objs(old_view);
    let ghost prefix_versions = write_permit_versions(prefix_view);
    let ghost old_versions = write_permit_versions(old_view);
    let last = old_view[old_view.len() - 1];

    broadcast use group_seq_axioms;

    assert(old_view == prefix_view.push(last));
    lemma_write_permit_versions_push(prefix_view, last);
    lemma_write_permit_versions_push(advanced_prefix_view, advanced_last);

    assert(!prefix_objs.contains(last.obj)) by {
        assert forall|i: int| #![auto] 0 <= i < prefix_view.len() implies prefix_view[i].obj
            != last.obj by {
            assert(prefix_view[i] == old_view[i]);
        }
    }

    assert forall|i: int|
        #![auto]
        0 <= i < advanced.view().len() implies advanced.view()[i].wf() by {
        if i < advanced_prefix_view.len() {
            assert(advanced.view()[i] == advanced_prefix_view[i]);
        }
    }

    assert forall|i: int, j: int|
        #![auto]
        0 <= i < j < advanced.view().len() implies advanced.view()[i].obj
        != advanced.view()[j].obj by {
        if j < advanced_prefix_view.len() {
            assert(advanced.view()[i] == advanced_prefix_view[i]);
            assert(advanced.view()[j] == advanced_prefix_view[j]);
        } else if i < advanced_prefix_view.len() {
            assert(advanced.view()[i] == advanced_prefix_view[i]);
            assert(prefix_objs.contains(advanced.view()[i].obj));
        }
    }

    assert forall|obj: ObjId| #![auto] advanced.objs().contains(obj) == old_objs.contains(obj) by {
        if advanced.objs().contains(obj) {
            let i = choose|i: int|
                0 <= i < advanced.view().len() && #[trigger] advanced.view()[i].obj == obj;
            if i < advanced_prefix_view.len() {
                assert(advanced.view()[i] == advanced_prefix_view[i]);
                assert(prefix_objs.contains(obj));
                let k = choose|k: int|
                    0 <= k < prefix_view.len() && #[trigger] prefix_view[k].obj == obj;
                assert(prefix_view[k] == old_view[k]);
            } else {
                assert(obj == last.obj);
            }
        } else if old_objs.contains(obj) {
            let i = choose|i: int| 0 <= i < old_view.len() && #[trigger] old_view[i].obj == obj;
            if i < prefix_view.len() {
                assert(prefix_view[i] == old_view[i]);
                assert(prefix_objs.contains(obj));
                let k = choose|k: int|
                    0 <= k < advanced_prefix_view.len() && #[trigger] advanced_prefix_view[k].obj
                        == obj;
                assert(advanced.view()[k] == advanced_prefix_view[k]);
            }
        }
    }

    lemma_write_permit_versions_domain_matches_objs(prefix_view);

    assert forall|obj: ObjId|
        #![auto]
        old_objs.contains(obj) implies advanced.versions().contains_key(obj)
        && advanced.versions()[obj] == old_versions[obj].next_spec() by {
        if obj == last.obj {
            assert(old_versions[obj] == last.version());
        } else {
            let i = choose|i: int| 0 <= i < old_view.len() && #[trigger] old_view[i].obj == obj;
            assert(prefix_view[i] == old_view[i]);
            assert(prefix_objs.contains(obj));
            assert(advanced.versions()[obj] == write_permit_versions(advanced_prefix_view)[obj]);
            assert(old_versions[obj] == prefix_versions[obj]);
        }
    }

    assert forall|i: int| #![auto] 0 <= i < advanced.view().len() implies advanced.view()[i].obj
        == old_view[i].obj && advanced.view()[i].auth_id == old_view[i].auth_id
        && advanced.view()[i].version() == old_view[i].version().next_spec() by {
        if i < advanced_prefix_view.len() {
            assert(advanced.view()[i] == advanced_prefix_view.push(advanced_last)[i]);
            assert(advanced_prefix_view.push(advanced_last)[i] == advanced_prefix_view[i]);
            assert(old_view[i] == prefix_view.push(last)[i]);
            assert(prefix_view.push(last)[i] == prefix_view[i]);
        } else {
            assert(i == old_view.len() - 1);
            assert(advanced.view()[i] == advanced_last);
            assert(old_view[i] == last);
        }
    }
}

/// Advance one object's committed version.
///
/// This is `exec` only in the Verus sense: it allocates the invariant-opening
/// credit internally, while the state transition itself is ghost.
pub fn commit_one(
    Tracked(inv): Tracked<&ObjInvariant>,
    Tracked(write_permit): Tracked<WritePermit>,
) -> (result: Tracked<WritePermit>)
    requires
        write_permit.wf(),
        write_permit.obj == inv.constant().0,
        write_permit.auth_id == inv.constant().1,
        write_permit.version().value < MAX_VERSION,
    ensures
        result@.wf(),
        result@.obj == write_permit.obj,
        result@.auth_id == write_permit.auth_id,
        result@.version() == write_permit.version().next_spec(),
{
    let Tracked(credit) = create_open_invariant_credit();
    let tracked WritePermit { obj, auth_id, ghost_var } = write_permit;
    let tracked mut ghost_var = ghost_var;
    proof {
        open_atomic_invariant_in_proof!(credit => inv => inner => {
            inner.auth.agree(&ghost_var);
            inner.auth.update(&mut ghost_var, ghost_var@.next_spec());
        });
    }
    Tracked(WritePermit { obj, auth_id, ghost_var })
}

/// Advance every write permit independently, one invariant per object.
pub fn commit_effects_concurrent_ghost(
    Tracked(invariants): Tracked<Seq<ObjInvariant>>,
    permits: WritePermitList,
) -> (result: WritePermitList)
    requires
        permits.wf(),
        permits.no_overflow(),
        write_permits_match_invariants(invariants, permits),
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
    decreases permits.len,
{
    let old_len = permits.len;
    let ghost old_view = permits.view();
    let ghost old_objs = permits.objs();
    let ghost old_versions = permits.versions();

    if old_len == 0 {
        proof {
            assert(old_view.len() == 0);
        }
        permits
    } else {
        proof {
            lemma_prefix_inputs(invariants, permits);
        }

        let tracked mut invs = invariants;
        let tracked last_inv = invs.tracked_pop();
        let WritePermitList { len: _, permits: Tracked(mut permit_seq) } = permits;
        let tracked last_permit = permit_seq.tracked_pop();
        let prefix = WritePermitList { len: old_len - 1, permits: Tracked(permit_seq) };
        let ghost prefix_view = prefix_write_permits(old_view);
        let ghost prefix_versions = write_permit_versions(prefix_view);

        proof {
            assert(prefix_view == old_view.take(old_view.len() - 1));
            assert(invs == invariants.take(invariants.len() - 1));
            assert(prefix.len == prefix_view.len());
            assert(prefix.view() == prefix_view);
            // wf, no_overflow, and invariant matching follow from lemma_prefix_inputs above.
            assert(prefix.wf());
            assert(prefix.no_overflow());
            assert(write_permits_match_invariants(invs, prefix));
        }

        let advanced_prefix = commit_effects_concurrent_ghost(Tracked(invs), prefix);
        let ghost advanced_prefix_view = advanced_prefix.view();
        let Tracked(advanced_last) = commit_one(Tracked(&last_inv), Tracked(last_permit));

        proof {
            // advanced_prefix_view == advanced_prefix.view() by definition;
            // wf and version facts follow from the recursive postcondition.
            assert(advanced_prefix_view.len() == prefix_view.len());
        }

        let WritePermitList { len: _, permits: Tracked(mut advanced_seq) } = advanced_prefix;
        proof {
            advanced_seq.tracked_push(advanced_last);
        }
        let advanced = WritePermitList { len: old_len, permits: Tracked(advanced_seq) };

        proof {
            assert(advanced.view() == advanced_prefix_view.push(advanced_last));
            lemma_reassemble_commit_step(old_view, advanced_prefix_view, advanced_last, advanced);
        }

        advanced
    }
}

/// Concurrent runtime + ghost commit step.
pub fn commit_effects_concurrent<S: CommitStore>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(invariants): Tracked<Seq<ObjInvariant>>,
    permits: WritePermitList,
) -> (result: WritePermitList)
    requires
        permits.wf(),
        permits.no_overflow(),
        write_permits_match_invariants(invariants, permits),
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
    store.apply(task_id, writes);
    commit_effects_concurrent_ghost(Tracked(invariants), permits)
}

} // verus!
