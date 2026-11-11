//! Pessimistic authority-transfer cell for one `(obj, seq)` slot.
//!
//! `AuthorityCell` holds a bare `AuthorityProtocol::Instance` and an atomic ready bit.
//! The bit's atomic invariant owns the instance's single `phase` token: the bit is set exactly when the phase is `Ready`.
//! A cell belongs to one store, which holds the slot while the bit is set.
//!
//! Publication is one atomic store that runs the publish transition and deposits the permit.
//! Consumption is one atomic swap; only a set bit lets it run the take transition.
//! Tokio wakeups grant no authority.
use super::authority_protocol::AuthorityProtocol;
pub(crate) use super::signal::Receipt;
use super::signal::{lost_wakeup, Wakeup};
use crate::framework::handoff::Handoff;
use crate::framework::permissions::{permit_for, Permit};
use crate::framework::store::{holds, CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use std::sync::Arc;
use vstd::atomic_ghost::*;
use vstd::prelude::*;

verus! {

/// The cell's instance and the store the cell belongs to.
type CellKey = (AuthorityProtocol::Instance, int);

/// The ready bit is set exactly when the resident phase token is `Ready`, and the cell's store
/// then holds the slot.
struct PhasePredicate;

impl AtomicInvariantPredicate<CellKey, bool, AuthorityProtocol::phase> for PhasePredicate {
    open spec fn atomic_inv(key: CellKey, ready: bool, phase: AuthorityProtocol::phase) -> bool {
        &&& phase.instance_id() == key.0.id()
        &&& ready == phase.value() is Ready
        &&& ready ==> holds(key.1, key.0.auth_id(), key.0.slot().0, key.0.slot().1)
    }
}

/// Each cell's instance id, keyed by its slot.
pub open spec fn cell_ids(cells: Seq<Arc<AuthorityCell>>) -> vstd::imap::IMap<ObjKey, InstanceId> {
    vstd::imap::IMap::new(
        |slot: ObjKey| exists|i: int| 0 <= i < cells.len() && #[trigger] cells[i].slot() == slot,
        |slot: ObjKey|
            cells[choose|i: int|
                0 <= i < cells.len() && #[trigger] cells[i].slot() == slot].inst_id(),
    )
}

/// No two cells share a slot.
pub open spec fn distinct_slots(cells: Seq<Arc<AuthorityCell>>) -> bool {
    forall|j: int, k: int|
        #![trigger cells[j].slot(), cells[k].slot()]
        0 <= j < k < cells.len() ==> cells[j].slot() != cells[k].slot()
}

/// Appending a cell with a fresh slot adds exactly its identity.
pub proof fn lemma_cell_ids_push(cells: Seq<Arc<AuthorityCell>>, cell: Arc<AuthorityCell>)
    requires
        distinct_slots(cells),
        forall|j: int| 0 <= j < cells.len() ==> #[trigger] cells[j].slot() != cell.slot(),
    ensures
        cell_ids(cells.push(cell)) == cell_ids(cells).insert(cell.slot(), cell.inst_id()),
{
    let pushed = cells.push(cell);
    assert forall|slot: ObjKey| #[trigger]
        cell_ids(pushed).contains_key(slot) <==> cell_ids(cells).insert(
            cell.slot(),
            cell.inst_id(),
        ).contains_key(slot) by {
        if slot == cell.slot() {
            assert(pushed[cells.len() as int].slot() == slot);
        } else if cell_ids(cells).contains_key(slot) {
            let j = choose|j: int| 0 <= j < cells.len() && #[trigger] cells[j].slot() == slot;
            assert(pushed[j].slot() == slot);
        }
    }
}

/// Per-slot one-shot authority-transfer cell.
pub struct AuthorityCell {
    ready: AtomicBool<CellKey, AuthorityProtocol::phase, PhasePredicate>,
    wakeup: Wakeup,
    /// Proof-level SM instance handle (zero exec cost).  Duplicable/constant;
    /// queried for the slot, auth id, and instance id.
    inst: Tracked<AuthorityProtocol::Instance>,
}

impl AuthorityCell {
    /// Ghost instance ID — links SM tokens to this specific cell.
    pub closed spec fn inst_id(&self) -> InstanceId {
        self.inst@.id()
    }

    /// The `(obj, seq)` slot this cell covers.
    pub closed spec fn slot(&self) -> (ObjId, SeqNum) {
        self.inst@.slot()
    }

    /// The authority id that a deposited `Permit` must carry.
    pub closed spec fn auth_id(&self) -> AuthorityId {
        self.inst@.auth_id()
    }

    /// The store this cell belongs to: publication needs it to hold the slot, and a take finds it so.
    pub closed spec fn store(&self) -> int {
        self.ready.constant().1
    }

    /// The atomic invariant holds this instance's phase token, and the wakeup serves this instance.
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        &&& self.ready.well_formed()
        &&& self.ready.constant().0 == self.inst@
        &&& self.wakeup.id() == self.inst@.id()
    }

    /// Create a fresh cell and return its two linear capabilities.
    ///
    /// The caller must distribute them exactly:
    /// * `publish_cap` → to whoever calls `publish_permit`
    /// * `take_cap`    → to whoever calls `wait_and_take` or `take_published`
    ///
    /// Token linearity (enforced by the SM) prevents any duplicate publish or
    /// take for the same slot.
    pub fn new(
        obj: ObjId,
        seq_num: SeqNum,
        Ghost(auth_id): Ghost<AuthorityId>,
        Ghost(store): Ghost<int>,
    ) -> (result: (
        Self,
        Tracked<AuthorityProtocol::publish_cap>,
        Tracked<AuthorityProtocol::take_cap>,
    ))
        ensures
            result.0.slot() == (obj, seq_num),
            result.0.auth_id() == auth_id,
            result.0.store() == store,
            result.1@.instance_id() == result.0.inst_id(),
            result.2@.instance_id() == result.0.inst_id(),
            result.2@.value(),
    {
        let tracked (
            Tracked(inst),
            Tracked(phase),
            Tracked(_published),
            Tracked(publish_cap),
            Tracked(take_cap),
            Tracked(_wait_ticket),
            Tracked(wakeup_cap),
        ) = AuthorityProtocol::Instance::new((obj, seq_num), auth_id, None);
        let ready = AtomicBool::new(Ghost((inst, store)), false, Tracked(phase));
        let cell = AuthorityCell {
            ready,
            wakeup: Wakeup::new(Tracked(wakeup_cap.tracked_unwrap())),
            inst: Tracked(inst),
        };
        (cell, Tracked(publish_cap.tracked_unwrap()), Tracked(take_cap.tracked_unwrap()))
    }

    /// Deposit the permit and set the ready bit in one atomic step, then wake the taker.
    /// Task completion requires the returned receipt, so a worker cannot skip publication.
    pub fn publish_permit(
        &self,
        Tracked(publish_cap): Tracked<AuthorityProtocol::publish_cap>,
        Tracked(permit): Tracked<Permit>,
    ) -> (receipt: Tracked<Receipt>)
        requires
            publish_cap.instance_id() == self.inst_id(),
            permit_for(permit, self.slot(), self.auth_id()),
            holds(self.store(), self.auth_id(), self.slot().0, self.slot().1),
        ensures
            receipt@.inst_id() == self.inst_id(),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked published;
        atomic_with_ghost!(self.ready => store(true); ghost phase => {
            published = self.inst.borrow().publish(permit, &mut phase, permit, publish_cap);
        });
        self.wakeup.signal(Tracked(published))
    }

    /// Await the predecessor publication once, then withdraw the permit.
    /// The permit's content follows from the SM invariants, not from the wakeup.
    pub async fn wait_and_take(&self, take_cap: Tracked<AuthorityProtocol::take_cap>) -> (result:
        Tracked<Permit>)
        requires
            take_cap@.instance_id() == self.inst_id(),
            take_cap@.value(),
        ensures
            permit_for(result@, self.slot(), self.auth_id()),
            holds(self.store(), self.auth_id(), self.slot().0, self.slot().1),
    {
        let (cap, Tracked(published)) = self.wait(take_cap).await ;
        self.take_published(cap, Tracked(&published))
    }

    /// Await the predecessor publication once; the result lets `take_published` withdraw the permit.
    pub async fn wait(&self, take_cap: Tracked<AuthorityProtocol::take_cap>) -> (ready: (
        Tracked<AuthorityProtocol::take_cap>,
        Tracked<AuthorityProtocol::published>,
    ))
        requires
            take_cap@.instance_id() == self.inst_id(),
            take_cap@.value(),
        ensures
            ready.0@.instance_id() == self.inst_id(),
            ready.1@.instance_id() == self.inst_id(),
    {
        let Tracked(cap) = take_cap;
        proof {
            use_type_invariant(self);
        }
        let tracked (Tracked(cap), Tracked(ticket)) = self.inst.borrow().begin_wait(cap);
        let Tracked(published) = self.wakeup.wait(Tracked(ticket)).await ;
        (Tracked(cap), Tracked(published))
    }

    /// Withdraw a published permit with one atomic swap.
    /// The swap runs the take transition only if it saw the ready bit;
    /// the `published` token proves that it did.
    pub fn take_published(
        &self,
        Tracked(cap): Tracked<AuthorityProtocol::take_cap>,
        Tracked(published): Tracked<&AuthorityProtocol::published>,
    ) -> (result: Tracked<Permit>)
        requires
            cap.instance_id() == self.inst_id(),
            published.instance_id() == self.inst_id(),
        ensures
            permit_for(result@, self.slot(), self.auth_id()),
            holds(self.store(), self.auth_id(), self.slot().0, self.slot().1),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked mut permit = None;
        let ready =
            atomic_with_ghost!(self.ready => swap(false); update prev -> next; ghost phase => {
            self.inst.borrow().published_is_ready(&phase, published, &cap);
            if prev {
                permit = Some(self.inst.borrow().take(&mut phase, cap));
            }
        });
        // Safety rests on the real bit; the `published` token makes this branch unreachable.
        if !ready {
            lost_wakeup();
        }
        Tracked(permit.tracked_unwrap())
    }
}

/// A handoff between threads of one store, through the atomic ready bit and the Tokio wakeup.
/// `AuthorityCell::wait` is its wait.
/// Declared in a module that precedes this one, it makes Verus reject `publish_permit` and
/// `take_published`, which then lose the definition of `PhasePredicate`.
impl<S: CommitStore> Handoff<S> for AuthorityCell {
    type ReleaseCap = Tracked<AuthorityProtocol::publish_cap>;

    type Ready = (Tracked<AuthorityProtocol::take_cap>, Tracked<AuthorityProtocol::published>);

    open spec fn slot(&self) -> ObjKey {
        AuthorityCell::slot(self)
    }

    open spec fn auth_id(&self) -> AuthorityId {
        AuthorityCell::auth_id(self)
    }

    open spec fn source(&self) -> int {
        self.store()
    }

    open spec fn destination(&self) -> int {
        self.store()
    }

    open spec fn can_release(
        &self,
        store: &StoreHandle<S, ReadWrite>,
        cap: Self::ReleaseCap,
    ) -> bool {
        cap@.instance_id() == self.inst_id()
    }

    open spec fn can_take(&self, store: &StoreHandle<S, ReadWrite>, ready: Self::Ready) -> bool {
        ready.0@.instance_id() == self.inst_id() && ready.1@.instance_id() == self.inst_id()
    }

    fn release(
        &self,
        store: &StoreHandle<S, ReadWrite>,
        cap: Self::ReleaseCap,
        permit: Tracked<Permit>,
    ) {
        let _ = self.publish_permit(cap, permit);
    }

    fn take(&self, store: &StoreHandle<S, ReadWrite>, ready: Self::Ready) -> (permit: Tracked<
        Permit,
    >) {
        self.take_published(ready.0, Tracked(ready.1.borrow()))
    }
}

/// The first accessor receives its initial permit directly; later accessors wait.
pub(crate) enum PriorCell {
    Initial(Ghost<(ObjId, AuthorityId)>),
    Predecessor(Arc<AuthorityCell>),
}

impl PriorCell {
    pub(crate) open spec fn slot(&self) -> (ObjId, SeqNum) {
        match self {
            Self::Initial(ids) => (ids@.0, SeqNum { value: INITIAL_VERSION }),
            Self::Predecessor(cell) => cell.slot(),
        }
    }

    pub(crate) open spec fn auth_id(&self) -> AuthorityId {
        match self {
            Self::Initial(ids) => ids@.1,
            Self::Predecessor(cell) => cell.auth_id(),
        }
    }

    /// The worker holds this cell's take capability, or the initial permit for its object, and
    /// `store` holds the slot once the worker has its permit.
    pub(crate) open spec fn accepts_input(
        &self,
        cap: Option<AuthorityProtocol::take_cap>,
        initial: vstd::imap::IMap<ObjId, Permit>,
        store: int,
    ) -> bool {
        match self {
            Self::Initial(ids) => initial.contains_key(ids@.0) && permit_for(
                initial[ids@.0],
                self.slot(),
                ids@.1,
            ) && holds(store, ids@.1, ids@.0, self.slot().1),
            Self::Predecessor(cell) => cap is Some && cap->Some_0.instance_id() == cell.inst_id()
                && cap->Some_0.value() && cell.store() == store,
        }
    }
}

} // verus!
