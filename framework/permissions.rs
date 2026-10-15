//! Per-object version authority and the permits held by tasks.
//!
//! Each shared invariant stores an authority token.
//! The matching permit moves between tasks and must accompany each version advance.
use super::gsm::ObjectVersion;
use super::types::*;
use vstd::imap::IMap;
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::iset::ISet;
use vstd::prelude::*;
use vstd::seq::{group_seq_lemmas, Seq};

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
        let (obj, auth_id) = key;
        &&& inner.instance.id() == auth_id
        &&& inner.instance.object() == obj
        &&& inner.auth.instance_id() == inner.instance.id()
        &&& inner.auth.value().value >= INITIAL_VERSION
    }
}

/// Shared per-object invariant carrying the authoritative committed version.
pub type ObjInvariant = AtomicInvariant<(ObjId, AuthorityId), ObjVersionInner, ObjVersionPred>;

/// Exclusive permit, covering reads and writes for one version.
pub tracked struct Permit {
    pub ghost obj: ObjId,
    pub ghost auth_id: AuthorityId,
    pub tracked token: ObjectVersion::permit,
}

impl Permit {
    /// The version carried by this permit.
    pub open spec fn version(self) -> SeqNum {
        self.token.value()
    }

    /// The token belongs to the declared authority and carries a valid version.
    pub open spec fn wf(self) -> bool {
        &&& self.token.instance_id() == self.auth_id
        &&& self.version().value >= INITIAL_VERSION
    }

    /// Model state represented by this permit and its matching authority.
    /// The object-version protocol requires their versions to agree.
    pub open spec fn state(self) -> ObjectVersion::State {
        ObjectVersion::State { object: self.obj, authority: self.version(), permit: self.version() }
    }
}

/// Create an object's shared invariant and its matching permit at the supplied version.
///
/// The namespace controls which invariants a proof may open together.
/// `commit_one` opens one invariant at a time, so objects may share a namespace.
pub proof fn init_obj_invariant(obj: ObjId, version: SeqNum, namespace: int) -> (tracked result: (
    ObjInvariant,
    Permit,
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
    let tracked permit = Permit { obj, auth_id, token };
    (inv, permit)
}

/// One task's exclusive permits, one per declared access object.
pub struct PermitList {
    /// Runtime length for loops; `wf` ties it to the ghost sequence length.
    pub len: usize,
    pub permits: Tracked<Seq<Permit>>,
}

impl PermitList {
    pub open spec fn view(self) -> Seq<Permit> {
        self.permits@
    }

    /// The accessed objects represented by this list.
    pub open spec fn objs(self) -> ISet<ObjId> {
        permit_objs(self.view())
    }

    /// The per-object versions represented by this list.
    pub open spec fn versions(self) -> IMap<ObjId, SeqNum> {
        permit_versions(self.view())
    }

    /// Every permit is well-formed and each object appears at most once.
    pub open spec fn wf(self) -> bool {
        &&& self.len == self.view().len()
        &&& forall|i: int| #![auto] 0 <= i < self.view().len() ==> self.view()[i].wf()
        &&& forall|i: int, j: int|
            #![auto]
            0 <= i < j < self.view().len() ==> self.view()[i].obj != self.view()[j].obj
    }

    /// Every permit can still be advanced by one step.
    pub open spec fn no_overflow(self) -> bool {
        forall|i: int|
            #![auto]
            0 <= i < self.view().len() ==> self.view()[i].version().can_advance()
    }

    /// Same objects and authorities in the same order, with each version advanced once.
    /// Includes the derived object-set and version-map facts needed by callers.
    pub open spec fn advanced_from(self, prior: Self) -> bool {
        &&& self.wf()
        &&& self.len == prior.len
        &&& self.objs() == prior.objs()
        &&& self.versions().dom() == self.objs()
        &&& forall|i: int|
            #![auto]
            0 <= i < self.view().len() ==> {
                &&& self.view()[i].obj == prior.view()[i].obj
                &&& self.view()[i].auth_id == prior.view()[i].auth_id
                &&& self.view()[i].version() == prior.view()[i].version().next_spec()
            }
        &&& forall|obj: ObjId|
            #![auto]
            prior.objs().contains(obj) ==> self.versions().contains_key(obj) && self.versions()[obj]
                == prior.versions()[obj].next_spec()
    }
}

/// The objects referenced by a permit sequence.
pub open spec fn permit_objs(permits: Seq<Permit>) -> ISet<ObjId> {
    ISet::new(
        |obj: ObjId| exists|i: int| 0 <= i < permits.len() && #[trigger] permits[i].obj == obj,
    )
}

/// The current per-object versions carried by a permit sequence.
///
/// Insert permits in sequence order; the last entry wins if an object repeats.
/// `PermitList::wf` rules out repeated objects in a task's permit list.
pub open spec fn permit_versions(permits: Seq<Permit>) -> IMap<ObjId, SeqNum>
    decreases permits.len(),
{
    if permits.len() == 0 {
        IMap::empty()
    } else {
        let prefix = permits.take(permits.len() - 1);
        let last = permits[permits.len() - 1];
        permit_versions(prefix).insert(last.obj, last.version())
    }
}

/// Project the per-permit overflow bound into the object-indexed version map.
pub(crate) proof fn lemma_permit_versions_no_overflow(permits: Seq<Permit>)
    requires
        forall|i: int| 0 <= i < permits.len() ==> #[trigger] permits[i].version().can_advance(),
    ensures
        forall|o: ObjId| #[trigger]
            permit_versions(permits).contains_key(o) ==> permit_versions(permits)[o].can_advance(),
    decreases permits.len(),
{
    if permits.len() > 0 {
        let prefix = permits.take(permits.len() - 1);
        let last = permits[permits.len() - 1];
        lemma_permit_versions_no_overflow(prefix);
        assert(last.version().can_advance());
        assert(permit_versions(permits) == permit_versions(prefix).insert(
            last.obj,
            last.version(),
        ));
        assert forall|o: ObjId| #[trigger]
            permit_versions(permits).contains_key(o) implies permit_versions(
            permits,
        )[o].can_advance() by {
            if o != last.obj {
                assert(permit_versions(prefix).contains_key(o));
            }
        }
    }
}

/// Advancing each permit preserves the object set and advances its version map.
pub(crate) proof fn lemma_advanced_versions_correspondence(before: Seq<Permit>, after: Seq<Permit>)
    requires
        before.len() == after.len(),
        forall|k: int| #![auto] 0 <= k < before.len() ==> before[k].version().can_advance(),
        forall|k: int|
            #![trigger before[k].obj]
            #![trigger after[k].obj]
            0 <= k < after.len() ==> after[k].obj == before[k].obj && after[k].version()
                == before[k].version().next_spec(),
    ensures
        permit_objs(after) == permit_objs(before),
        permit_versions(after).dom() == permit_objs(after),
        forall|obj: ObjId|
            #![auto]
            permit_objs(before).contains(obj) ==> permit_versions(after).contains_key(obj)
                && permit_versions(after)[obj] == permit_versions(before)[obj].next_spec(),
    decreases before.len(),
{
    broadcast use group_seq_lemmas;

    assert(permit_objs(after) =~= permit_objs(before));
    if before.len() > 0 {
        let before_prefix = before.take(before.len() - 1);
        let after_prefix = after.take(after.len() - 1);
        let last = before[before.len() - 1];

        lemma_advanced_versions_correspondence(before_prefix, after_prefix);
        assert forall|o: ObjId| #[trigger] permit_objs(after).contains(o) implies permit_versions(
            after,
        ).contains_key(o) by {
            let j = choose|j: int| 0 <= j < after.len() && #[trigger] after[j].obj == o;
            if j < after_prefix.len() {
                assert(after_prefix[j].obj == o);
                assert(permit_objs(after_prefix).contains(o));
            }
        }
        assert(permit_versions(after).dom() =~= permit_objs(after));

        assert forall|obj: ObjId|
            #![auto]
            permit_objs(before).contains(obj) implies permit_versions(after).contains_key(obj)
            && permit_versions(after)[obj] == permit_versions(before)[obj].next_spec() by {
            if obj != last.obj {
                let k = choose|k: int| 0 <= k < before.len() && #[trigger] before[k].obj == obj;
                assert(before_prefix[k].obj == obj);
                assert(permit_objs(before_prefix).contains(obj));
            }
        }
    }
}

} // verus!
