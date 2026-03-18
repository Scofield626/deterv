// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Concurrent `commit_effects` boundary built from per-object invariants.
use super::concurrent_ghost::*;
use super::types::*;
use vstd::invariant::{create_open_invariant_credit, open_atomic_invariant_in_proof};
use vstd::prelude::*;
use vstd::seq::{group_seq_axioms, Seq};

verus! {

/// One invariant per fragment, aligned positionally.
pub open spec fn write_frag_seq_matches_invariants(
    invariants: Seq<ObjInvariant>,
    frags: Seq<WriteFrag>,
) -> bool {
    &&& invariants.len() == frags.len()
    &&& forall|i: int|
        0 <= i < invariants.len() ==> frags[i].obj == invariants[i].constant().0 && frags[i].auth_id
            == invariants[i].constant().1
}

/// One invariant per fragment, aligned positionally.
pub open spec fn write_frags_match_invariants(
    invariants: Seq<ObjInvariant>,
    frags: WriteFragList,
) -> bool {
    write_frag_seq_matches_invariants(invariants, frags.view())
}

pub open spec fn prefix_write_frags(frags: Seq<WriteFrag>) -> Seq<WriteFrag>
    recommends
        frags.len() > 0,
{
    frags.take(frags.len() - 1)
}

proof fn lemma_prefix_inputs(invariants: Seq<ObjInvariant>, frags: WriteFragList)
    requires
        frags.wf(),
        frags.no_overflow(),
        write_frags_match_invariants(invariants, frags),
        frags.len > 0,
    ensures
        forall|i: int|
            0 <= i < prefix_write_frags(frags.view()).len() ==> prefix_write_frags(
                frags.view(),
            )[i].wf(),
        forall|i: int, j: int|
            0 <= i < j < prefix_write_frags(frags.view()).len() ==> prefix_write_frags(
                frags.view(),
            )[i].obj != prefix_write_frags(frags.view())[j].obj,
        forall|i: int|
            0 <= i < prefix_write_frags(frags.view()).len() ==> prefix_write_frags(
                frags.view(),
            )[i].version().value < u64::MAX,
        write_frag_seq_matches_invariants(
            invariants.take(invariants.len() - 1),
            prefix_write_frags(frags.view()),
        ),
{
    let prefix = prefix_write_frags(frags.view());
    assert(frags.view().len() > 0);
    assert(write_frag_seq_matches_invariants(invariants, frags.view()));
    assert(invariants.len() == frags.view().len());
    assert(invariants.len() > 0);
    assert(prefix.len() == frags.view().len() - 1);

    assert forall|i: int| 0 <= i < prefix.len() implies prefix[i].wf() by {
        assert(prefix[i] == frags.view()[i]);
    }

    assert forall|i: int, j: int| 0 <= i < j < prefix.len() implies prefix[i].obj
        != prefix[j].obj by {
        assert(prefix[i] == frags.view()[i]);
        assert(prefix[j] == frags.view()[j]);
    }

    assert forall|i: int| 0 <= i < prefix.len() implies prefix[i].version().value < u64::MAX by {
        assert(prefix[i] == frags.view()[i]);
    }

    assert(write_frag_seq_matches_invariants(invariants.take(invariants.len() - 1), prefix)) by {
        assert(invariants.take(invariants.len() - 1).len() == prefix.len());
        assert forall|i: int|
            0 <= i < invariants.take(invariants.len() - 1).len() implies prefix[i].obj
            == invariants.take(invariants.len() - 1)[i].constant().0 && prefix[i].auth_id
            == invariants.take(invariants.len() - 1)[i].constant().1 by {
            assert(prefix[i] == frags.view()[i]);
            assert(invariants.take(invariants.len() - 1)[i] == invariants[i]);
        }
    }
}

proof fn lemma_reassemble_commit_step(
    old_view: Seq<WriteFrag>,
    advanced_prefix_view: Seq<WriteFrag>,
    advanced_last: WriteFrag,
    advanced: WriteFragList,
)
    requires
        old_view.len() > 0,
        forall|i: int| 0 <= i < old_view.len() ==> old_view[i].wf(),
        forall|i: int, j: int| 0 <= i < j < old_view.len() ==> old_view[i].obj != old_view[j].obj,
        forall|i: int| 0 <= i < advanced_prefix_view.len() ==> advanced_prefix_view[i].wf(),
        forall|i: int, j: int|
            0 <= i < j < advanced_prefix_view.len() ==> advanced_prefix_view[i].obj
                != advanced_prefix_view[j].obj,
        advanced_prefix_view.len() == prefix_write_frags(old_view).len(),
        write_frag_objs(advanced_prefix_view) == write_frag_objs(prefix_write_frags(old_view)),
        forall|obj: ObjId| #[trigger]
            write_frag_objs(prefix_write_frags(old_view)).contains(obj) ==> write_frag_versions(
                advanced_prefix_view,
            ).contains_key(obj) && write_frag_versions(advanced_prefix_view)[obj]
                == write_frag_versions(prefix_write_frags(old_view))[obj].next_spec(),
        advanced_last.wf(),
        advanced_last.obj == old_view[old_view.len() - 1].obj,
        advanced_last.version() == old_view[old_view.len() - 1].version().next_spec(),
        advanced.view() == advanced_prefix_view.push(advanced_last),
        advanced.len == old_view.len(),
    ensures
        advanced.wf(),
        advanced.objs() == write_frag_objs(old_view),
        forall|obj: ObjId|
            write_frag_objs(old_view).contains(obj) ==> advanced.versions().contains_key(obj)
                && advanced.versions()[obj] == write_frag_versions(old_view)[obj].next_spec(),
{
    let prefix_view = prefix_write_frags(old_view);
    let ghost prefix_objs = write_frag_objs(prefix_view);
    let ghost old_objs = write_frag_objs(old_view);
    let ghost prefix_versions = write_frag_versions(prefix_view);
    let ghost old_versions = write_frag_versions(old_view);
    let last = old_view[old_view.len() - 1];

    broadcast use group_seq_axioms;

    assert(old_view == prefix_view.push(last));
    lemma_write_frag_versions_push(prefix_view, last);
    assert(old_versions == prefix_versions.insert(last.obj, last.version()));

    lemma_write_frag_versions_push(advanced_prefix_view, advanced_last);
    assert(advanced.versions() == write_frag_versions(advanced_prefix_view).insert(
        advanced_last.obj,
        advanced_last.version(),
    ));

    assert(prefix_view.len() == old_view.len() - 1);
    assert(advanced.view().len() == advanced_prefix_view.len() + 1);
    assert(advanced.view().len() == old_view.len());
    assert(advanced.len == advanced.view().len());

    assert(!prefix_objs.contains(last.obj)) by {
        assert forall|i: int| 0 <= i < prefix_view.len() implies prefix_view[i].obj != last.obj by {
            assert(prefix_view[i] == old_view[i]);
            assert(last == old_view[old_view.len() - 1]);
        }
    }

    assert forall|i: int| 0 <= i < advanced.view().len() implies advanced.view()[i].wf() by {
        if i < advanced_prefix_view.len() {
            assert(advanced.view()[i] == advanced_prefix_view[i]);
        } else {
            assert(i == advanced_prefix_view.len());
            assert(advanced.view()[i] == advanced_last);
        }
    }

    assert forall|i: int, j: int| 0 <= i < j < advanced.view().len() implies advanced.view()[i].obj
        != advanced.view()[j].obj by {
        if j < advanced_prefix_view.len() {
            assert(advanced.view()[i] == advanced_prefix_view[i]);
            assert(advanced.view()[j] == advanced_prefix_view[j]);
        } else {
            assert(j == advanced_prefix_view.len());
            assert(advanced.view()[j] == advanced_last);
            if i < advanced_prefix_view.len() {
                assert(advanced.view()[i] == advanced_prefix_view[i]);
                assert(write_frag_objs(advanced_prefix_view).contains(advanced.view()[i].obj));
                assert(prefix_objs.contains(advanced.view()[i].obj));
                if advanced.view()[i].obj == advanced.view()[j].obj {
                    assert(advanced.view()[j].obj == advanced_last.obj);
                    assert(advanced_last.obj == last.obj);
                    assert(prefix_objs.contains(last.obj));
                    assert(false);
                }
            }
        }
    }
    assert(advanced.wf());

    assert forall|obj: ObjId| advanced.objs().contains(obj) == old_objs.contains(obj) by {
        if advanced.objs().contains(obj) {
            let i = choose|i: int| 0 <= i < advanced.view().len() && advanced.view()[i].obj == obj;
            if i < advanced_prefix_view.len() {
                assert(advanced.view()[i] == advanced_prefix_view[i]);
                assert(write_frag_objs(advanced_prefix_view).contains(obj));
                assert(prefix_objs.contains(obj));
                let k = choose|k: int| 0 <= k < prefix_view.len() && prefix_view[k].obj == obj;
                assert(prefix_view[k] == old_view[k]);
                assert(old_objs.contains(obj));
            } else {
                assert(i == advanced_prefix_view.len());
                assert(advanced.view()[i] == advanced_last);
                assert(obj == advanced_last.obj);
                assert(obj == last.obj);
                assert(old_objs.contains(obj));
            }
        } else if old_objs.contains(obj) {
            let i = choose|i: int| 0 <= i < old_view.len() && old_view[i].obj == obj;
            if i < prefix_view.len() {
                assert(prefix_view[i] == old_view[i]);
                assert(prefix_objs.contains(obj));
                assert(write_frag_objs(advanced_prefix_view).contains(obj));
                let k = choose|k: int|
                    0 <= k < advanced_prefix_view.len() && advanced_prefix_view[k].obj == obj;
                assert(advanced.view()[k] == advanced_prefix_view[k]);
                assert(advanced.objs().contains(obj));
            } else {
                assert(i == old_view.len() - 1);
                assert(obj == last.obj);
                assert(advanced_last.obj == obj);
                assert(advanced.objs().contains(obj));
            }
        }
    }
    assert(advanced.objs() == old_objs);

    lemma_write_frag_versions_domain_matches_objs(prefix_view);

    assert forall|obj: ObjId| old_objs.contains(obj) implies advanced.versions().contains_key(obj)
        && advanced.versions()[obj] == old_versions[obj].next_spec() by {
        if obj == last.obj {
            assert(advanced.versions().contains_key(obj));
            assert(advanced.versions()[obj] == advanced_last.version());
            assert(advanced_last.version() == last.version().next_spec());
            assert(old_versions[obj] == last.version());
        } else {
            let i = choose|i: int| 0 <= i < old_view.len() && old_view[i].obj == obj;
            if i < prefix_view.len() {
                assert(prefix_view[i] == old_view[i]);
                assert(prefix_objs.contains(obj));
            } else {
                assert(i == old_view.len() - 1);
                assert(obj == last.obj);
                assert(false);
            }
            assert(write_frag_objs(prefix_write_frags(old_view)).contains(obj));
            assert(prefix_versions.contains_key(obj));
            assert(write_frag_versions(advanced_prefix_view).contains_key(obj)
                && write_frag_versions(advanced_prefix_view)[obj] == write_frag_versions(
                prefix_write_frags(old_view),
            )[obj].next_spec());
            assert(write_frag_versions(advanced_prefix_view)[obj]
                == prefix_versions[obj].next_spec());
            assert(advanced.versions()[obj] == write_frag_versions(advanced_prefix_view)[obj]);
            assert(old_versions[obj] == prefix_versions[obj]);
        }
    }
}

/// Advance one object's committed version.
///
/// This is `exec` only in the Verus sense: it allocates the invariant-opening
/// credit internally, while the state transition itself is ghost.
pub fn commit_one(
    Tracked(inv): Tracked<&ObjInvariant>,
    Tracked(write_frag): Tracked<WriteFrag>,
) -> (result: Tracked<WriteFrag>)
    requires
        write_frag.wf(),
        write_frag.obj == inv.constant().0,
        write_frag.auth_id == inv.constant().1,
        write_frag.version().value < u64::MAX,
    ensures
        result@.wf(),
        result@.obj == write_frag.obj,
        result@.auth_id == write_frag.auth_id,
        result@.version() == write_frag.version().next_spec(),
{
    let Tracked(credit) = create_open_invariant_credit();
    let tracked WriteFrag { obj, auth_id, frag } = write_frag;
    let tracked mut frag = frag;
    proof {
        open_atomic_invariant_in_proof!(credit => inv => inner => {
            inner.auth.agree(&frag);
            inner.auth.update(&mut frag, frag@.next_spec());
        });
    }
    Tracked(WriteFrag { obj, auth_id, frag })
}

/// Advance every fragment independently, one invariant per object.
pub fn commit_effects_concurrent(
    Tracked(invariants): Tracked<Seq<ObjInvariant>>,
    frags: WriteFragList,
) -> (result: WriteFragList)
    requires
        frags.wf(),
        frags.no_overflow(),
        write_frags_match_invariants(invariants, frags),
    ensures
        result.wf(),
        result.len == frags.len,
        result.objs() == frags.objs(),
        forall|obj: ObjId|
            frags.objs().contains(obj) ==> result.versions().contains_key(obj)
                && result.versions()[obj] == frags.versions()[obj].next_spec(),
    decreases frags.len,
{
    let old_len = frags.len;
    let ghost old_view = frags.view();
    let ghost old_objs = frags.objs();
    let ghost old_versions = frags.versions();

    if old_len == 0 {
        proof {
            assert(old_view.len() == 0);
        }
        frags
    } else {
        proof {
            lemma_prefix_inputs(invariants, frags);
        }

        let tracked mut invs = invariants;
        let tracked last_inv = invs.tracked_pop();
        let WriteFragList { len: _, frags: Tracked(mut frag_seq) } = frags;
        let tracked last_frag = frag_seq.tracked_pop();
        let prefix = WriteFragList { len: old_len - 1, frags: Tracked(frag_seq) };
        let ghost prefix_view = prefix_write_frags(old_view);
        let ghost prefix_versions = write_frag_versions(prefix_view);

        proof {
            assert(prefix_view == old_view.take(old_view.len() - 1));
            assert(invs == invariants.take(invariants.len() - 1));
            assert(prefix.len == prefix_view.len());
            assert(prefix.view() == prefix_view);
            assert(forall|i: int| 0 <= i < prefix_view.len() ==> prefix_view[i].wf());
            assert(forall|i: int, j: int|
                0 <= i < j < prefix_view.len() ==> prefix_view[i].obj != prefix_view[j].obj);
            assert(prefix.wf());
            assert(forall|i: int|
                0 <= i < prefix_view.len() ==> prefix_view[i].version().value < u64::MAX);
            assert(prefix.no_overflow());
            assert(write_frag_seq_matches_invariants(invs, prefix_view));
            assert(write_frags_match_invariants(invs, prefix));
        }

        let advanced_prefix = commit_effects_concurrent(Tracked(invs), prefix);
        let ghost advanced_prefix_view = advanced_prefix.view();
        let Tracked(advanced_last) = commit_one(Tracked(&last_inv), Tracked(last_frag));

        proof {
            assert forall|i: int|
                0 <= i < advanced_prefix_view.len() implies advanced_prefix_view[i].wf() by {
                assert(advanced_prefix.view()[i] == advanced_prefix_view[i]);
            }
            assert forall|i: int, j: int|
                0 <= i < j < advanced_prefix_view.len() implies advanced_prefix_view[i].obj
                != advanced_prefix_view[j].obj by {
                assert(advanced_prefix.view()[i] == advanced_prefix_view[i]);
                assert(advanced_prefix.view()[j] == advanced_prefix_view[j]);
            }
            assert(advanced_prefix.len == prefix.len);
            assert(advanced_prefix.len == advanced_prefix_view.len());
            assert(advanced_prefix_view.len() == prefix_view.len());
            assert forall|obj: ObjId|
                write_frag_objs(prefix_view).contains(obj) implies write_frag_versions(
                advanced_prefix_view,
            ).contains_key(obj) && write_frag_versions(advanced_prefix_view)[obj]
                == prefix_versions[obj].next_spec() by {
                assert(advanced_prefix.versions().contains_key(obj));
                assert(advanced_prefix.versions()[obj] == prefix_versions[obj].next_spec());
            }
        }

        let WriteFragList { len: _, frags: Tracked(mut advanced_seq) } = advanced_prefix;
        proof {
            advanced_seq.tracked_push(advanced_last);
        }
        let advanced = WriteFragList { len: old_len, frags: Tracked(advanced_seq) };

        proof {
            assert(advanced.view() == advanced_prefix_view.push(advanced_last));
            lemma_reassemble_commit_step(old_view, advanced_prefix_view, advanced_last, advanced);
            assert(advanced.objs() == old_objs);
            assert forall|obj: ObjId|
                old_objs.contains(obj) implies advanced.versions().contains_key(obj)
                && advanced.versions()[obj] == old_versions[obj].next_spec() by {}
        }

        advanced
    }
}

} // verus!
