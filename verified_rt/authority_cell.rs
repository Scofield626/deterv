//! Pessimistic authority-transfer cell for one `(obj, seq)` slot.
//!
//! `AuthorityCell` holds a bare `AuthorityProtocol::Instance` and an atomic ready bit.
//! The bit's atomic invariant owns the instance's single `phase` token: the bit is set exactly when the phase is `Ready`.
//!
//! Publication is one atomic store that runs the publish transition and deposits the permit.
//! Consumption is one atomic swap; only a set bit lets it run the take transition.
//! Tokio wakeups grant no authority.
use super::authority_protocol::{do_publish, do_take, new_authority_split, AuthorityProtocol};
use super::signal::{lost_wakeup, Signaled, Wakeup};
use crate::framework::permissions::Permit;
use crate::framework::types::*;
use std::sync::Arc;
use vstd::atomic_ghost::*;
use vstd::prelude::*;

verus! {

/// The ready bit is set exactly when the resident phase token is `Ready`.
struct PhasePredicate;

impl AtomicInvariantPredicate<InstanceId, bool, AuthorityProtocol::phase> for PhasePredicate {
    open spec fn atomic_inv(id: InstanceId, ready: bool, phase: AuthorityProtocol::phase) -> bool {
        &&& phase.instance_id() == id
        &&& ready == phase.value() is Ready
    }
}

/// Evidence that a cell's permit was published and its taker's wakeup was signaled.
pub tracked struct Receipt {
    tracked published: AuthorityProtocol::published,
    tracked signaled: Signaled,
}

impl Receipt {
    /// The signal woke this cell's own wakeup.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        self.signaled.id() == self.published.instance_id()
    }

    /// The instance of the cell whose publication this receipt records.
    pub closed spec fn inst_id(self) -> InstanceId {
        self.published.instance_id()
    }

    /// The `published` token, which lets `take_published` take the permit without a wakeup.
    pub proof fn published(tracked &self) -> (tracked published: &AuthorityProtocol::published)
        ensures
            published.instance_id() == self.inst_id(),
    {
        &self.published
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
    ready: AtomicBool<InstanceId, AuthorityProtocol::phase, PhasePredicate>,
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

    /// The atomic invariant holds this instance's phase token, and the wakeup serves this instance.
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        &&& self.ready.well_formed()
        &&& self.ready.constant() == self.inst@.id()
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
    pub fn new(obj: ObjId, seq_num: SeqNum, Ghost(auth_id): Ghost<AuthorityId>) -> (result: (
        Self,
        Tracked<AuthorityProtocol::publish_cap>,
        Tracked<AuthorityProtocol::take_cap>,
    ))
        ensures
            result.0.slot() == (obj, seq_num),
            result.0.auth_id() == auth_id,
            result.1@.instance_id() == result.0.inst_id(),
            result.2@.instance_id() == result.0.inst_id(),
            result.2@.value(),
    {
        let tracked (inst, phase, pub_cap, take_cap, wakeup_cap) = new_authority_split(
            (obj, seq_num),
            auth_id,
        );
        let ready = AtomicBool::new(Ghost(inst.id()), false, Tracked(phase));
        let cell = AuthorityCell {
            ready,
            wakeup: Wakeup::new(Tracked(wakeup_cap)),
            inst: Tracked(inst),
        };
        (cell, Tracked(pub_cap), Tracked(take_cap))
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
            permit.wf(),
            permit.obj == self.slot().0,
            permit.version() == self.slot().1,
            permit.auth_id == self.auth_id(),
        ensures
            receipt@.inst_id() == self.inst_id(),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked published;
        atomic_with_ghost!(self.ready => store(true); ghost phase => {
            published = do_publish(self.inst.borrow(), &mut phase, publish_cap, permit);
        });
        let Tracked(signaled) = self.wakeup.signal(Tracked(&published));
        Tracked(Receipt { published, signaled })
    }

    /// Await the predecessor publication once, then withdraw the permit.
    /// The permit's content follows from the SM invariants, not from the wakeup.
    pub async fn wait_and_take(&self, take_cap: Tracked<AuthorityProtocol::take_cap>) -> (result:
        Tracked<Permit>)
        requires
            take_cap@.instance_id() == self.inst_id(),
            take_cap@.value(),
        ensures
            result@.wf(),
            result@.obj == self.slot().0,
            result@.version() == self.slot().1,
            result@.auth_id == self.auth_id(),
    {
        let Tracked(cap) = take_cap;
        proof {
            use_type_invariant(self);
        }
        let tracked (Tracked(cap), Tracked(ticket)) = self.inst.borrow().begin_wait(cap);
        let Tracked(published) = self.wakeup.wait(Tracked(ticket)).await ;
        self.take_published(Tracked(cap), Tracked(&published))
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
            result@.wf(),
            result@.obj == self.slot().0,
            result@.version() == self.slot().1,
            result@.auth_id == self.auth_id(),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked mut permit = None;
        let ready =
            atomic_with_ghost!(self.ready => swap(false); update prev -> next; ghost phase => {
            self.inst.borrow().published_is_ready(&phase, published, &cap);
            if prev {
                permit = Some(do_take(self.inst.borrow(), &mut phase, cap));
            }
        });
        // Safety rests on the real bit; the `published` token makes this branch unreachable.
        if !ready {
            lost_wakeup();
        }
        Tracked(permit.tracked_unwrap())
    }
}

/// The first accessor receives its initial permit directly; later accessors wait.
pub(crate) enum PriorCell {
    Initial(Ghost<(ObjId, AuthorityId)>),
    Predecessor(Arc<AuthorityCell>),
}

pub(crate) tracked enum PriorToken {
    Initial(Permit),
    Predecessor(AuthorityProtocol::take_cap),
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

    pub(crate) open spec fn accepts(&self, token: PriorToken) -> bool {
        match (self, token) {
            (Self::Initial(ids), PriorToken::Initial(permit)) => permit.wf() && permit.obj == ids@.0
                && permit.version().value == INITIAL_VERSION && permit.auth_id == ids@.1,
            (Self::Predecessor(cell), PriorToken::Predecessor(cap)) => cap.instance_id()
                == cell.inst_id() && cap.value(),
            _ => false,
        }
    }

    pub(crate) open spec fn accepts_input(
        &self,
        cap: Option<AuthorityProtocol::take_cap>,
        initial: vstd::imap::IMap<ObjId, Permit>,
    ) -> bool {
        match self {
            Self::Initial(ids) => initial.contains_key(ids@.0) && self.accepts(
                PriorToken::Initial(initial[ids@.0]),
            ),
            Self::Predecessor(_) => cap is Some && self.accepts(
                PriorToken::Predecessor(cap->Some_0),
            ),
        }
    }

    pub(crate) async fn wait_and_take(&self, token: Tracked<PriorToken>) -> (result: Tracked<
        Permit,
    >)
        requires
            self.accepts(token@),
        ensures
            result@.wf(),
            result@.obj == self.slot().0,
            result@.version() == self.slot().1,
            result@.auth_id == self.auth_id(),
    {
        let Tracked(token) = token;
        match self {
            Self::Initial(_) => {
                let tracked permit = match token {
                    PriorToken::Initial(permit) => permit,
                    _ => {
                        assert(false);
                        vstd::pervasive::proof_from_false()
                    },
                };
                Tracked(permit)
            },
            Self::Predecessor(cell) => {
                let tracked cap = match token {
                    PriorToken::Predecessor(cap) => cap,
                    _ => {
                        assert(false);
                        vstd::pervasive::proof_from_false()
                    },
                };
                cell.wait_and_take(Tracked(cap)).await
            },
        }
    }
}

} // verus!
