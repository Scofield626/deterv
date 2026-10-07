//! Per-object ghost authority for concurrent `commit_effects`.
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
        &&& inner.instance.id() == key.1
        &&& inner.instance.object() == key.0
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

    /// Permit well-formedness.
    pub open spec fn wf(self) -> bool {
        &&& self.token.instance_id() == self.auth_id
        &&& self.version().value >= INITIAL_VERSION
    }

    /// Agreement with the matching object invariant determines the local state.
    pub open spec fn state(self) -> ObjectVersion::State {
        ObjectVersion::State { object: self.obj, authority: self.version(), permit: self.version() }
    }
}

/// One task's exclusive permits, one per declared access object.
pub struct PermitList {
    pub len: usize,
    pub permits: Tracked<Seq<Permit>>,
}

/// The objects referenced by a permit sequence.
pub open spec fn permit_objs(permits: Seq<Permit>) -> ISet<ObjId> {
    ISet::new(
        |obj: ObjId| exists|i: int| 0 <= i < permits.len() && #[trigger] permits[i].obj == obj,
    )
}

/// The current per-object versions carried by a permit sequence.
///
/// This folds from the right by peeling off the last permit. The map is
/// therefore "last entry wins", so callers rely on `PermitList::wf()` to
/// ensure each object appears at most once.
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

impl PermitList {
    pub open spec fn view(self) -> Seq<Permit> {
        self.permits@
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
            0 <= i < self.view().len() ==> self.view()[i].version().value < MAX_VERSION
    }

    /// Same permits in the same order, each advanced by exactly one version.
    pub open spec fn advanced_from(self, prior: Self) -> bool {
        &&& self.wf()
        &&& self.len == prior.len
        &&& self.objs() == prior.objs()
        &&& forall|i: int|
            #![auto]
            0 <= i < self.view().len() ==> self.view()[i].obj == prior.view()[i].obj
                && self.view()[i].auth_id == prior.view()[i].auth_id && self.view()[i].version()
                == prior.view()[i].version().next_spec()
        &&& forall|obj: ObjId|
            #![auto]
            prior.objs().contains(obj) ==> self.versions().contains_key(obj) && self.versions()[obj]
                == prior.versions()[obj].next_spec()
    }

    /// The accessed objects represented by this list.
    pub open spec fn objs(self) -> ISet<ObjId> {
        permit_objs(self.view())
    }

    /// The per-object versions represented by this list.
    pub open spec fn versions(self) -> IMap<ObjId, SeqNum> {
        permit_versions(self.view())
    }
}

/// Initialization for one object: build the invariant and the initial permit.
///
/// Callers choose the invariant namespace. Distinct namespaces are only needed
/// when multiple object invariants may be opened simultaneously in one proof
/// context; the concurrent commit path in this module opens them one at a time.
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

/// Advancing each permit preserves the object set and advances its version map.
pub(crate) proof fn lemma_advanced_versions_correspondence(
    old_view: Seq<Permit>,
    advanced_view: Seq<Permit>,
)
    requires
        old_view.len() == advanced_view.len(),
        forall|k: int|
            #![auto]
            0 <= k < old_view.len() ==> old_view[k].version().value < MAX_VERSION,
        forall|k: int|
            #![auto]
            0 <= k < advanced_view.len() ==> advanced_view[k].obj == old_view[k].obj
                && advanced_view[k].version() == old_view[k].version().next_spec(),
    ensures
        permit_objs(advanced_view) == permit_objs(old_view),
        forall|obj: ObjId|
            #![auto]
            permit_objs(old_view).contains(obj) ==> permit_versions(advanced_view).contains_key(obj)
                && permit_versions(advanced_view)[obj] == permit_versions(
                old_view,
            )[obj].next_spec(),
    decreases old_view.len(),
{
    broadcast use group_seq_lemmas;

    if old_view.len() == 0 {
        assert(permit_objs(advanced_view) =~= permit_objs(old_view));
    } else {
        let old_prefix = old_view.take(old_view.len() - 1);
        let advanced_prefix = advanced_view.take(advanced_view.len() - 1);
        let old_last = old_view[old_view.len() - 1];

        lemma_advanced_versions_correspondence(old_prefix, advanced_prefix);

        assert forall|obj: ObjId|
            #![auto]
            permit_objs(advanced_view).contains(obj) == permit_objs(old_view).contains(obj) by {
            if permit_objs(advanced_view).contains(obj) {
                let k = choose|k: int|
                    0 <= k < advanced_view.len() && #[trigger] advanced_view[k].obj == obj;
                assert(old_view[k].obj == obj);
            } else if permit_objs(old_view).contains(obj) {
                let k = choose|k: int| 0 <= k < old_view.len() && #[trigger] old_view[k].obj == obj;
                assert(advanced_view[k].obj == obj);
            }
        }
        assert(permit_objs(advanced_view) =~= permit_objs(old_view));

        assert forall|obj: ObjId|
            #![auto]
            permit_objs(old_view).contains(obj) implies permit_versions(advanced_view).contains_key(
            obj,
        ) && permit_versions(advanced_view)[obj] == permit_versions(old_view)[obj].next_spec() by {
            if obj != old_last.obj {
                let k = choose|k: int| 0 <= k < old_view.len() && #[trigger] old_view[k].obj == obj;
                assert(k < old_prefix.len());
                assert(old_prefix[k].obj == obj);
                assert(permit_objs(old_prefix).contains(obj));
            }
        }
    }
}

} // verus!
