// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Per-object ghost authority for concurrent `commit_effects`.
use super::types::*;
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::{group_seq_axioms, Seq};
use vstd::set::Set;
use vstd::tokens::frac::{GhostVar, GhostVarAuth};

verus! {

/// Authoritative committed version stored inside one object invariant.
pub tracked struct ObjVersionInner {
    pub tracked auth: GhostVarAuth<SeqNum>,
}

/// Invariant predicate for one object's authoritative version token.
pub struct ObjVersionPred;

impl InvariantPredicate<(ObjId, int), ObjVersionInner> for ObjVersionPred {
    open spec fn inv(key: (ObjId, int), inner: ObjVersionInner) -> bool {
        &&& inner.auth.id() == key.1
        &&& inner.auth@.value >= INITIAL_VERSION
    }
}

/// Shared per-object invariant carrying the authoritative committed version.
pub type ObjInvariant = AtomicInvariant<(ObjId, int), ObjVersionInner, ObjVersionPred>;

/// Linear fragment carried by the task that currently owns write authority.
pub tracked struct WriteFrag {
    pub ghost obj: ObjId,
    pub ghost auth_id: int,
    pub tracked frag: GhostVar<SeqNum>,
}

impl WriteFrag {
    /// The version carried by this fragment.
    pub open spec fn version(self) -> SeqNum {
        self.frag@
    }

    /// Fragment well-formedness.
    pub open spec fn wf(self) -> bool {
        &&& self.frag.id() == self.auth_id
        &&& self.version().value >= INITIAL_VERSION
    }
}

/// One task's fragments, one per written object.
pub struct WriteFragList {
    pub len: usize,
    pub frags: Tracked<Seq<WriteFrag>>,
}

/// The objects referenced by a fragment sequence.
pub open spec fn write_frag_objs(frags: Seq<WriteFrag>) -> Set<ObjId> {
    Set::new(|obj: ObjId| exists|i: int| 0 <= i < frags.len() && frags[i].obj == obj)
}

/// The current per-object versions carried by a fragment sequence.
///
/// This folds from the right by peeling off the last fragment. The map is
/// therefore "last write wins", so callers rely on `WriteFragList::wf()` to
/// ensure each object appears at most once.
pub open spec fn write_frag_versions(frags: Seq<WriteFrag>) -> Map<ObjId, SeqNum>
    decreases frags.len(),
{
    if frags.len() == 0 {
        Map::empty()
    } else {
        let prefix = frags.take(frags.len() - 1);
        let last = frags[frags.len() - 1];
        write_frag_versions(prefix).insert(last.obj, last.version())
    }
}

impl WriteFragList {
    pub open spec fn view(self) -> Seq<WriteFrag> {
        self.frags@
    }

    /// Every fragment is well-formed and each object appears at most once.
    pub open spec fn wf(self) -> bool {
        &&& self.len == self.view().len()
        &&& forall|i: int| 0 <= i < self.view().len() ==> self.view()[i].wf()
        &&& forall|i: int, j: int|
            0 <= i < j < self.view().len() ==> self.view()[i].obj != self.view()[j].obj
    }

    /// Every fragment can still be advanced by one step.
    pub open spec fn no_overflow(self) -> bool {
        forall|i: int| 0 <= i < self.view().len() ==> self.view()[i].version().value < u64::MAX
    }

    /// The written objects represented by this list.
    pub open spec fn objs(self) -> Set<ObjId> {
        write_frag_objs(self.view())
    }

    /// The per-object versions represented by this list.
    pub open spec fn versions(self) -> Map<ObjId, SeqNum> {
        write_frag_versions(self.view())
    }
}

/// Initialization for one object: build the invariant and the initial fragment.
///
/// Callers choose the invariant namespace. Distinct namespaces are only needed
/// when multiple object invariants may be opened simultaneously in one proof
/// context; the concurrent commit path in this module opens them one at a time.
pub proof fn init_obj_invariant(obj: ObjId, version: SeqNum, namespace: int) -> (tracked result: (
    ObjInvariant,
    WriteFrag,
))
    requires
        version.value >= INITIAL_VERSION,
    ensures
        result.0.constant().0 == obj,
        result.0.constant().1 == result.1.auth_id,
        result.1.obj == obj,
        result.1.version() == version,
        result.1.wf(),
{
    let tracked (auth, frag) = GhostVarAuth::new(version);
    let ghost auth_id = auth.id();
    let tracked inv = ObjInvariant::new((obj, auth_id), ObjVersionInner { auth }, namespace);
    let tracked write_frag = WriteFrag { obj, auth_id, frag };
    (inv, write_frag)
}

/// The recursive version map has the same domain as the object set view.
pub(crate) proof fn lemma_write_frag_versions_domain_matches_objs(frags: Seq<WriteFrag>)
    ensures
        forall|obj: ObjId| #[trigger]
            write_frag_versions(frags).contains_key(obj) == #[trigger] write_frag_objs(
                frags,
            ).contains(obj),
    decreases frags.len(),
{
    if frags.len() == 0 {
        assert forall|obj: ObjId| #[trigger]
            write_frag_versions(frags).contains_key(obj) == #[trigger] write_frag_objs(
                frags,
            ).contains(obj) by {}
    } else {
        let prefix = frags.take(frags.len() - 1);
        let last = frags[frags.len() - 1];
        lemma_write_frag_versions_domain_matches_objs(prefix);
        assert forall|obj: ObjId| #[trigger]
            write_frag_versions(frags).contains_key(obj) == #[trigger] write_frag_objs(
                frags,
            ).contains(obj) by {
            if obj == last.obj {
                assert(write_frag_versions(frags).contains_key(obj));
                assert(write_frag_objs(frags).contains(obj));
            } else {
                assert(write_frag_versions(frags).contains_key(obj) == write_frag_versions(
                    prefix,
                ).contains_key(obj));
                if write_frag_objs(frags).contains(obj) {
                    let i = choose|i: int| 0 <= i < frags.len() && frags[i].obj == obj;
                    if i < prefix.len() {
                        assert(prefix[i].obj == frags[i].obj);
                        assert(write_frag_objs(prefix).contains(obj));
                    } else {
                        assert(i == frags.len() - 1);
                        assert(frags[i].obj == last.obj);
                        assert(obj == last.obj);
                    }
                } else if write_frag_objs(prefix).contains(obj) {
                    let i = choose|i: int| 0 <= i < prefix.len() && prefix[i].obj == obj;
                    assert(frags[i].obj == prefix[i].obj);
                    assert(write_frag_objs(frags).contains(obj));
                }
            }
        }
    }
}

/// Appending one fragment appends one map entry.
pub(crate) proof fn lemma_write_frag_versions_push(frags: Seq<WriteFrag>, frag: WriteFrag)
    ensures
        write_frag_versions(frags.push(frag)) == write_frag_versions(frags).insert(
            frag.obj,
            frag.version(),
        ),
{
    broadcast use group_seq_axioms;

    assert(frags.push(frag).take(frags.push(frag).len() - 1) =~= frags);
}

} // verus!
