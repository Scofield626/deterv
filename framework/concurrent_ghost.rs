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

/// Exclusive access permit, covering reads and writes for one version.
pub tracked struct WritePermit {
    pub ghost obj: ObjId,
    pub ghost auth_id: int,
    pub tracked ghost_var: GhostVar<SeqNum>,
}

impl WritePermit {
    /// The version carried by this write permit.
    pub open spec fn version(self) -> SeqNum {
        self.ghost_var@
    }

    /// Write permit well-formedness.
    pub open spec fn wf(self) -> bool {
        &&& self.ghost_var.id() == self.auth_id
        &&& self.version().value >= INITIAL_VERSION
    }
}

/// One task's exclusive permits, one per declared access object.
pub struct WritePermitList {
    pub len: usize,
    pub permits: Tracked<Seq<WritePermit>>,
}

/// The objects referenced by a write permit sequence.
pub open spec fn write_permit_objs(permits: Seq<WritePermit>) -> Set<ObjId> {
    Set::new(|obj: ObjId| exists|i: int| 0 <= i < permits.len() && #[trigger] permits[i].obj == obj)
}

/// The current per-object versions carried by a write permit sequence.
///
/// This folds from the right by peeling off the last write permit. The map is
/// therefore "last write wins", so callers rely on `WritePermitList::wf()` to
/// ensure each object appears at most once.
pub open spec fn write_permit_versions(permits: Seq<WritePermit>) -> Map<ObjId, SeqNum>
    decreases permits.len(),
{
    if permits.len() == 0 {
        Map::empty()
    } else {
        let prefix = permits.take(permits.len() - 1);
        let last = permits[permits.len() - 1];
        write_permit_versions(prefix).insert(last.obj, last.version())
    }
}

impl WritePermitList {
    pub open spec fn view(self) -> Seq<WritePermit> {
        self.permits@
    }

    /// Every write permit is well-formed and each object appears at most once.
    pub open spec fn wf(self) -> bool {
        &&& self.len == self.view().len()
        &&& forall|i: int| #![auto] 0 <= i < self.view().len() ==> self.view()[i].wf()
        &&& forall|i: int, j: int|
            #![auto]
            0 <= i < j < self.view().len() ==> self.view()[i].obj != self.view()[j].obj
    }

    /// Every write permit can still be advanced by one step.
    pub open spec fn no_overflow(self) -> bool {
        forall|i: int|
            #![auto]
            0 <= i < self.view().len() ==> self.view()[i].version().value < MAX_VERSION
    }

    /// The accessed objects represented by this list.
    pub open spec fn objs(self) -> Set<ObjId> {
        write_permit_objs(self.view())
    }

    /// The per-object versions represented by this list.
    pub open spec fn versions(self) -> Map<ObjId, SeqNum> {
        write_permit_versions(self.view())
    }
}

/// Initialization for one object: build the invariant and the initial write permit.
///
/// Callers choose the invariant namespace. Distinct namespaces are only needed
/// when multiple object invariants may be opened simultaneously in one proof
/// context; the concurrent commit path in this module opens them one at a time.
pub proof fn init_obj_invariant(obj: ObjId, version: SeqNum, namespace: int) -> (tracked result: (
    ObjInvariant,
    WritePermit,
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
    let tracked (auth, ghost_var) = GhostVarAuth::new(version);
    let ghost auth_id = auth.id();
    let tracked inv = ObjInvariant::new((obj, auth_id), ObjVersionInner { auth }, namespace);
    let tracked write_permit = WritePermit { obj, auth_id, ghost_var };
    (inv, write_permit)
}

/// The recursive version map has the same domain as the object set view.
pub(crate) proof fn lemma_write_permit_versions_domain_matches_objs(permits: Seq<WritePermit>)
    ensures
        forall|obj: ObjId| #[trigger]
            write_permit_versions(permits).contains_key(obj) == #[trigger] write_permit_objs(
                permits,
            ).contains(obj),
    decreases permits.len(),
{
    if permits.len() == 0 {
        assert forall|obj: ObjId| #[trigger]
            write_permit_versions(permits).contains_key(obj) == #[trigger] write_permit_objs(
                permits,
            ).contains(obj) by {}
    } else {
        let prefix = permits.take(permits.len() - 1);
        let last = permits[permits.len() - 1];
        lemma_write_permit_versions_domain_matches_objs(prefix);
        assert forall|obj: ObjId| #[trigger]
            write_permit_versions(permits).contains_key(obj) == #[trigger] write_permit_objs(
                permits,
            ).contains(obj) by {
            if obj == last.obj {
                assert(write_permit_versions(permits).contains_key(obj));
                assert(write_permit_objs(permits).contains(obj));
            } else {
                assert(write_permit_versions(permits).contains_key(obj) == write_permit_versions(
                    prefix,
                ).contains_key(obj));
                if write_permit_objs(permits).contains(obj) {
                    let i = choose|i: int|
                        0 <= i < permits.len() && #[trigger] permits[i].obj == obj;
                    if i < prefix.len() {
                        assert(prefix[i].obj == permits[i].obj);
                        assert(write_permit_objs(prefix).contains(obj));
                    } else {
                        assert(i == permits.len() - 1);
                        assert(permits[i].obj == last.obj);
                        assert(obj == last.obj);
                    }
                } else if write_permit_objs(prefix).contains(obj) {
                    let i = choose|i: int| 0 <= i < prefix.len() && #[trigger] prefix[i].obj == obj;
                    assert(permits[i].obj == prefix[i].obj);
                    assert(write_permit_objs(permits).contains(obj));
                }
            }
        }
    }
}

/// Appending one write permit appends one map entry.
pub(crate) proof fn lemma_write_permit_versions_push(
    permits: Seq<WritePermit>,
    ghost_var: WritePermit,
)
    ensures
        write_permit_versions(permits.push(ghost_var)) == write_permit_versions(permits).insert(
            ghost_var.obj,
            ghost_var.version(),
        ),
{
    broadcast use group_seq_axioms;

    assert(permits.push(ghost_var).take(permits.push(ghost_var).len() - 1) =~= permits);
}

} // verus!
