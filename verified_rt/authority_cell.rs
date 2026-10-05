//! Pessimistic authority-transfer cell for one `(obj, seq)` slot.
//!
//! `AuthorityCell` wraps a bare `AuthorityProtocol::Instance` (duplicable,
//! constant — it stays in the `Arc`-shared cell) and a `GhostOneShot<phase>`
//! one-shot ghost channel that relays the single linear `phase` token from the
//! publishing task to the taking task.
//!
//! # The handoff is real (Option B)
//!
//! `publish_permit` runs the verified `do_publish` (Pending→Ready deposit of the
//! `AccessPermit` into SM storage) and then `chan.send`s the now-`Ready` phase
//! token.  `wait_and_take` `chan.wait`s for that token and runs the verified
//! `do_take` (withdraw).  The returned permit's `wf`/slot/version/`auth_id` are
//! **proven** from the SM `wf_authority_content` invariant — no `assume_new`.
//!
//! # Trust surface
//!
//! | Boundary               | Reason                                            |
//! |------------------------|---------------------------------------------------|
//! | `GhostOneShot::{send,wait}` | the cross-thread relay of the one `phase` token (Tokio notification permit); content is constrained by the channel predicate |
//!
//! Zero `assume(false)` and zero `assume_new` in this module.  The publish and
//! take transitions themselves are verified.
use super::authority_protocol::{do_publish, do_take, new_authority_split, AuthorityProtocol};
use super::signal::GhostOneShot;
use crate::framework::permissions::AccessPermit;
use crate::framework::types::*;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// Per-slot one-shot authority-transfer cell.
///
/// Stores the SM `Instance` (read through `slot()`/`auth_id()`/`inst_id()`) and
/// a `GhostOneShot<phase>` channel whose acceptance predicate is pinned to this
/// instance: it only accepts a `Ready` phase token for this instance.
pub struct AuthorityCell {
    chan: GhostOneShot<AuthorityProtocol::phase>,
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

    /// The authority id that a deposited `AccessPermit` must carry.
    pub closed spec fn auth_id(&self) -> AuthorityId {
        self.inst@.auth_id()
    }

    /// The channel only accepts a `Ready` phase token for this cell's instance.
    /// This ties `chan.wait`'s output to `do_take`'s precondition.
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        forall|p: AuthorityProtocol::phase|
            #![trigger (self.chan.pred())(p)]
            (self.chan.pred())(p) <==> (p.instance_id() == self.inst@.id() && p.value() is Ready)
    }

    /// Create a fresh cell and return the three linear tokens it emits.
    ///
    /// The caller must distribute them exactly:
    /// * `publish_cap` + `phase` → to whoever calls `publish_permit`
    /// * `take_cap`              → to whoever calls `wait_and_take`
    ///
    /// Token linearity (enforced by the SM) prevents any duplicate publish or
    /// take for the same slot.
    pub fn new(obj: ObjId, seq_num: SeqNum, Ghost(auth_id): Ghost<AuthorityId>) -> (result: (
        Self,
        Tracked<AuthorityProtocol::publish_cap>,
        Tracked<AuthorityProtocol::phase>,
        Tracked<AuthorityProtocol::take_cap>,
    ))
        ensures
            result.0.slot() == (obj, seq_num),
            result.0.auth_id() == auth_id,
            result.1@.instance_id() == result.0.inst_id(),
            result.2@.instance_id() == result.0.inst_id(),
            result.2@.value() is Pending,
            result.3@.instance_id() == result.0.inst_id(),
    {
        let tracked (inst, phase, pub_cap, take_cap) = new_authority_split((obj, seq_num), auth_id);
        let ghost inst_id = inst.id();
        let chan = GhostOneShot::new(
            Ghost(|p: AuthorityProtocol::phase| p.instance_id() == inst_id && p.value() is Ready),
        );
        let cell = AuthorityCell { chan, inst: Tracked(inst) };
        proof {
            assert(cell.wf()) by {
                assert forall|p: AuthorityProtocol::phase|
                    #![trigger (cell.chan.pred())(p)]
                    (cell.chan.pred())(p) <==> (p.instance_id() == cell.inst@.id()
                        && p.value() is Ready) by {}
            }
        }
        (cell, Tracked(pub_cap), Tracked(phase), Tracked(take_cap))
    }

    /// Deposit the access permit (verified `do_publish`) and relay the now-`Ready`
    /// phase token to the taker.
    pub fn publish_permit(
        &self,
        Tracked(publish_cap): Tracked<AuthorityProtocol::publish_cap>,
        Tracked(phase): Tracked<AuthorityProtocol::phase>,
        Tracked(permit): Tracked<AccessPermit>,
    )
        requires
            publish_cap.instance_id() == self.inst_id(),
            phase.instance_id() == self.inst_id(),
            phase.value() is Pending,
            permit.wf(),
            permit.obj == self.slot().0,
            permit.version() == self.slot().1,
            permit.auth_id == self.auth_id(),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked mut phase = phase;
        proof {
            do_publish(self.inst.borrow(), &mut phase, publish_cap, permit);
            // `phase` is now Ready for this instance ⇒ accepted by the channel.
            assert((self.chan.pred())(phase));
        }
        self.chan.send(Tracked(phase));
    }

    /// Await the predecessor publication, then withdraw the permit
    /// (verified `do_take`).  Its postconditions are **proven** from the SM
    /// invariants via the channel predicate — no `assume_new`.
    pub async fn wait_and_take(&self, take_cap: Tracked<AuthorityProtocol::take_cap>) -> (result:
        Tracked<AccessPermit>)
        requires
            take_cap@.instance_id() == self.inst_id(),
        ensures
            result@.wf(),
            result@.obj == self.slot().0,
            result@.version() == self.slot().1,
            result@.auth_id == self.auth_id(),
    {
        let Tracked(take_cap) = take_cap;
        proof {
            use_type_invariant(self);
        }
        let Tracked(phase) = self.chan.wait().await ;
        let tracked permit;
        proof {
            // `chan.wait` ensures `(self.chan.pred())(phase)`; the type invariant
            // turns that into `phase.value() is Ready && instance matches`.
            assert((self.chan.pred())(phase));
            permit = do_take(self.inst.borrow(), phase, take_cap);
        }
        Tracked(permit)
    }
}

/// The first accessor receives its initial permit directly; later accessors wait.
pub(crate) enum PriorCell {
    Initial(Ghost<(ObjId, AuthorityId)>),
    Predecessor(Arc<AuthorityCell>),
}

pub(crate) tracked enum PriorToken {
    Initial(AccessPermit),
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
                == cell.inst_id(),
            _ => false,
        }
    }

    pub(crate) open spec fn accepts_input(
        &self,
        cap: Option<AuthorityProtocol::take_cap>,
        initial: vstd::imap::IMap<ObjId, AccessPermit>,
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
        AccessPermit,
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
