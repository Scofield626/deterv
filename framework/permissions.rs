//! Per-object ghost authority for concurrent `commit_effects`.
use super::gsm::ObjectVersion;
use super::types::*;
use vstd::imap::IMap;
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::iset::ISet;
use vstd::prelude::*;
use vstd::seq::{group_seq_axioms, Seq};

verus! {

/// Authoritative committed version stored inside one object invariant.
pub tracked struct ObjVersionInner {
    pub tracked instance: ObjectVersion::Instance,
    pub tracked auth: ObjectVersion::authority,
}

/// Invariant predicate for one object's authoritative version token.
pub struct ObjVersionPred;

impl InvariantPredicate<(ObjId, AuthorityId), ObjVersionInner> for ObjVersionPred {
    open spec fn inv(key: (ObjId, AuthorityId), inner: ObjVersionInner) -> bool {
        &&& inner.instance.id() == key.1
        &&& inner.instance.object() == key.0
        &&& inner.auth.instance_id() == inner.instance.id()
        &&& inner.auth.value().value >= INITIAL_VERSION
    }
}

/// Shared per-object invariant carrying the authoritative committed version.
pub type ObjInvariant = AtomicInvariant<(ObjId, AuthorityId), ObjVersionInner, ObjVersionPred>;

/// Exclusive access permit, covering reads and writes for one version.
pub tracked struct AccessPermit {
    pub ghost obj: ObjId,
    pub ghost auth_id: AuthorityId,
    pub tracked token: ObjectVersion::access,
}

impl AccessPermit {
    /// The version carried by this access permit.
    pub open spec fn version(self) -> SeqNum {
        self.token.value()
    }

    /// Access permit well-formedness.
    pub open spec fn wf(self) -> bool {
        &&& self.token.instance_id() == self.auth_id
        &&& self.version().value >= INITIAL_VERSION
    }

    /// Agreement with the matching object invariant determines the local state.
    pub open spec fn state(self) -> ObjectVersion::State {
        ObjectVersion::State { object: self.obj, authority: self.version(), access: self.version() }
    }
}

/// One task's exclusive permits, one per declared access object.
pub struct AccessPermitList {
    pub len: usize,
    pub permits: Tracked<Seq<AccessPermit>>,
}

/// The objects referenced by an access permit sequence.
pub open spec fn access_permit_objs(permits: Seq<AccessPermit>) -> ISet<ObjId> {
    ISet::new(
        |obj: ObjId| exists|i: int| 0 <= i < permits.len() && #[trigger] permits[i].obj == obj,
    )
}

/// The current per-object versions carried by an access permit sequence.
///
/// This folds from the right by peeling off the last access permit. The map is
/// therefore "last entry wins", so callers rely on `AccessPermitList::wf()` to
/// ensure each object appears at most once.
pub open spec fn access_permit_versions(permits: Seq<AccessPermit>) -> IMap<ObjId, SeqNum>
    decreases permits.len(),
{
    if permits.len() == 0 {
        IMap::empty()
    } else {
        let prefix = permits.take(permits.len() - 1);
        let last = permits[permits.len() - 1];
        access_permit_versions(prefix).insert(last.obj, last.version())
    }
}

impl AccessPermitList {
    pub open spec fn view(self) -> Seq<AccessPermit> {
        self.permits@
    }

    /// Every access permit is well-formed and each object appears at most once.
    pub open spec fn wf(self) -> bool {
        &&& self.len == self.view().len()
        &&& forall|i: int| #![auto] 0 <= i < self.view().len() ==> self.view()[i].wf()
        &&& forall|i: int, j: int|
            #![auto]
            0 <= i < j < self.view().len() ==> self.view()[i].obj != self.view()[j].obj
    }

    /// Every access permit can still be advanced by one step.
    pub open spec fn no_overflow(self) -> bool {
        forall|i: int|
            #![auto]
            0 <= i < self.view().len() ==> self.view()[i].version().value < MAX_VERSION
    }

    /// The accessed objects represented by this list.
    pub open spec fn objs(self) -> ISet<ObjId> {
        access_permit_objs(self.view())
    }

    /// The per-object versions represented by this list.
    pub open spec fn versions(self) -> IMap<ObjId, SeqNum> {
        access_permit_versions(self.view())
    }
}

/// Initialization for one object: build the invariant and the initial access permit.
///
/// Callers choose the invariant namespace. Distinct namespaces are only needed
/// when multiple object invariants may be opened simultaneously in one proof
/// context; the concurrent commit path in this module opens them one at a time.
pub proof fn init_obj_invariant(obj: ObjId, version: SeqNum, namespace: int) -> (tracked result: (
    ObjInvariant,
    AccessPermit,
))
    requires
        version.value >= INITIAL_VERSION,
    ensures
        result.0.constant().0 == obj,
        result.0.constant().1 == result.1.auth_id,
        result.1.obj == obj,
        result.1.version() == version,
        result.1.wf(),
        ObjectVersion::State::new(result.1.state(), obj, version),
{
    let tracked (Tracked(instance), Tracked(auth), Tracked(token)) = ObjectVersion::Instance::new(
        obj,
        version,
    );
    let ghost auth_id = instance.id();
    let tracked inv = ObjInvariant::new(
        (obj, auth_id),
        ObjVersionInner { instance, auth },
        namespace,
    );
    let tracked access_permit = AccessPermit { obj, auth_id, token };
    (inv, access_permit)
}

/// Appending one access permit appends one map entry.
pub(crate) proof fn lemma_access_permit_versions_push(
    permits: Seq<AccessPermit>,
    ghost_var: AccessPermit,
)
    ensures
        access_permit_versions(permits.push(ghost_var)) == access_permit_versions(permits).insert(
            ghost_var.obj,
            ghost_var.version(),
        ),
{
    broadcast use group_seq_axioms;

    assert(permits.push(ghost_var).take(permits.push(ghost_var).len() - 1) =~= permits);
}

} // verus!
