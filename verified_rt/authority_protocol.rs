// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! `AuthorityProtocol` — VerusSync one-shot permit-handoff state machine.
//!
//! One instance per `(ObjId, SeqNum)` slot.
//!
//! # Phase progression (ghost)
//!
//! ```
//! Pending  --[publish]--> Ready  --[take]--> Taken
//! ```
//!
//! The phase is tracked explicitly and tied to the token/storage shape by
//! invariants:
//!
//! | phase | publish_cap | take_cap | authority  |
//! |-------|-------------|----------|------------|
//! | 0     | Some        | Some     | None       |
//! | 1     | None        | Some     | Some(p)    |
//! | 2     | None        | None     | None       |
//!
//! # Trust surface
//!
//! The SM itself is fully verified (all inductive proofs close).  The single
//! residual trust lives in `AuthorityCell::wait_and_take`, which relies on
//! `TrustedNotify` semantics — "wait returns only after publish has deposited
//! the permit and called notify".  That trust is encoded as `external_body` on
//! `wait_and_take`, not as `assume(false)` inside proof code.
use verus_state_machines_macros::tokenized_state_machine;

use crate::framework::concurrent_ghost::WritePermit;
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

/// Lifecycle phase of a single `AuthorityProtocol` instance.
///
/// The SM guarantees the progression `Pending → Ready → Taken`; no other
/// transitions exist, so `wf_phase_bounds` (previously needed when `phase`
/// was `int`) is now enforced by the type.
pub enum AuthorityPhase {
    Pending,
    Ready,
    Taken,
}

} // verus!
tokenized_state_machine! { AuthorityProtocol {
    fields {
        /// Slot identity — constant for the lifetime of the instance.
        #[sharding(constant)]
        pub slot: (ObjId, SeqNum),

        /// Authority id matching the `WritePermit` that will be published.
        #[sharding(constant)]
        pub auth_id: int,

        /// Explicit lifecycle phase.
        #[sharding(variable)]
        pub phase: AuthorityPhase,

        /// The write permit held in the cell.  Present iff the publisher has
        /// deposited it and the taker has not yet withdrawn it.
        #[sharding(storage_option)]
        pub authority: Option<WritePermit>,

        /// One-shot publish authority.  Starts `Some`; consumed by `publish`.
        #[sharding(option)]
        pub publish_cap: Option<()>,

        /// One-shot take authority.  Starts `Some`; consumed by `take`.
        #[sharding(option)]
        pub take_cap: Option<()>,
    }

    // -------------------------------------------------------------------------
    // Initialisation
    // -------------------------------------------------------------------------

    init! {
        new(slot: (ObjId, SeqNum), auth_id: int) {
            init slot        = slot;
            init auth_id     = auth_id;
            init phase       = AuthorityPhase::Pending;
            init authority   = Option::None;
            init publish_cap = Option::Some(());
            init take_cap    = Option::Some(());
        }
    }

    // -------------------------------------------------------------------------
    // Transitions
    // -------------------------------------------------------------------------

    /// Publisher deposits the write permit.  Consumes the `publish_cap` token.
    transition! {
        publish(p: WritePermit) {
            // Permit must be well-formed and match this slot.
            require pre.phase is Pending;
            require p.wf();
            require p.obj    == pre.slot.0;
            require p.version() == pre.slot.1;
            require p.auth_id   == pre.auth_id;

            remove publish_cap -= Some(());
            update phase        = AuthorityPhase::Ready;
            deposit authority   += Some(p);
        }
    }

    /// Taker withdraws the write permit.  Consumes the `take_cap` token.
    ///
    /// The `wf_phase_storage` invariant proves `authority is Some` given that
    /// `phase == Ready` (enforced directly by the transition precondition).
    transition! {
        take() {
            require pre.phase is Ready;
            remove take_cap -= Some(());
            update phase     = AuthorityPhase::Taken;
            withdraw authority -= Some(let p);
            // Expose the withdrawn permit's content to callers of the generated
            // exchange method.  `pre.phase is Ready` gives `authority is Some`
            // (wf_phase_storage), and `wf_authority_content` then pins the shape;
            // these asserts propagate as postconditions on the returned permit.
            assert(p.wf());
            assert(p.obj == pre.slot.0);
            assert(p.version() == pre.slot.1);
            assert(p.auth_id == pre.auth_id);
        }
    }

    // -------------------------------------------------------------------------
    // Invariants
    // -------------------------------------------------------------------------

    /// Publish authority is present iff the slot is still pending.
    #[invariant]
    pub fn wf_publish_phase(&self) -> bool {
        self.phase is Pending <==> self.publish_cap is Some
    }

    /// Take authority is present until the slot has been consumed.
    #[invariant]
    pub fn wf_take_phase(&self) -> bool {
        !(self.phase is Taken) <==> self.take_cap is Some
    }

    /// Storage agreement: authority is present iff the slot is ready.
    #[invariant]
    pub fn wf_phase_storage(&self) -> bool {
        self.phase is Ready <==> self.authority is Some
    }

    /// Permit content well-formedness when authority is present.
    #[invariant]
    pub fn wf_authority_content(&self) -> bool {
        self.authority is Some ==>
            self.authority->Some_0.wf()
            && self.authority->Some_0.obj     == self.slot.0
            && self.authority->Some_0.version() == self.slot.1
            && self.authority->Some_0.auth_id   == self.auth_id
    }

    // -------------------------------------------------------------------------
    // Inductive proofs
    // -------------------------------------------------------------------------

    #[inductive(new)]
    fn new_inductive(post: Self, slot: (ObjId, SeqNum), auth_id: int) {
        // post: phase=Pending, publish_cap=Some, take_cap=Some, authority=None
        // All four phase-shape invariants hold by direct evaluation.
        // wf_authority_content: None is Some ==> ...  (vacuously true) ✓
    }

    #[inductive(publish)]
    fn publish_inductive(pre: Self, post: Self, p: WritePermit) {
        // pre.phase=Pending, so pre.publish_cap is Some and pre.take_cap is Some.
        assert(pre.publish_cap is Some);
        assert(pre.take_cap is Some);
        // post: phase=Ready, publish_cap=None, take_cap=Some, authority=Some(p)
        // The phase-shape invariants follow by direct evaluation.
        // wf_authority_content: Some(p) is Some ==> p.wf() && p.obj==slot.0 && ...
        //   follows from transition requires ✓
    }

    #[inductive(take)]
    fn take_inductive(pre: Self, post: Self) {
        // pre.phase=Ready, so pre.publish_cap is None, pre.take_cap is Some,
        // and pre.authority is Some.
        assert(pre.publish_cap is None);
        assert(pre.take_cap is Some);
        // post: phase=Taken, take_cap=None, publish_cap=None, authority=None
        // The phase-shape invariants follow by direct evaluation.
        // wf_authority_content: None is Some ==> ...  (vacuously true) ✓
    }
}}

verus! {

/// Tracked owner for one protocol instance plus its phase token.
pub tracked struct AuthorityInstance {
    tracked inst: AuthorityProtocol::Instance,
    tracked phase: AuthorityProtocol::phase,
}

impl AuthorityInstance {
    pub closed spec fn wf(self) -> bool {
        self.phase.instance_id() == self.inst.id()
    }

    pub closed spec fn id(self) -> InstanceId {
        self.inst.id()
    }

    pub closed spec fn slot(self) -> (ObjId, SeqNum) {
        self.inst.slot()
    }

    pub closed spec fn auth_id(self) -> int {
        self.inst.auth_id()
    }

    pub closed spec fn phase_value(self) -> int {
        match self.phase.value() {
            AuthorityPhase::Pending => 0int,
            AuthorityPhase::Ready => 1int,
            AuthorityPhase::Taken => 2int,
        }
    }

    pub proof fn publish(
        tracked &mut self,
        tracked publish_cap: AuthorityProtocol::publish_cap,
        tracked permit: WritePermit,
    )
        requires
            old(self).wf(),
            old(self).phase_value() == 0int,
            publish_cap.instance_id() == old(self).id(),
            permit.wf(),
            permit.obj == old(self).slot().0,
            permit.version() == old(self).slot().1,
            permit.auth_id == old(self).auth_id(),
        ensures
            self.wf(),
            self.id() == old(self).id(),
            self.slot() == old(self).slot(),
            self.auth_id() == old(self).auth_id(),
            self.phase_value() == 1int,
    {
        self.inst.publish(permit, &mut self.phase, permit, publish_cap);
    }

    pub proof fn take(
        tracked &mut self,
        tracked take_cap: AuthorityProtocol::take_cap,
    ) -> (tracked permit: WritePermit)
        requires
            old(self).wf(),
            old(self).phase_value() == 1int,
            take_cap.instance_id() == old(self).id(),
        ensures
            self.wf(),
            self.id() == old(self).id(),
            self.slot() == old(self).slot(),
            self.auth_id() == old(self).auth_id(),
            self.phase_value() == 2int,
    {
        self.inst.take(&mut self.phase, take_cap)
    }
}

/// Create a fresh protocol instance and return the two linear cap tokens.
///
/// The `publish_cap` goes to whoever will call `publish_permit`.
/// The `take_cap` goes to whoever will call `wait_and_take`.
pub proof fn new_authority_instance(slot: (ObjId, SeqNum), auth_id: int) -> (tracked result: (
    AuthorityInstance,
    AuthorityProtocol::publish_cap,
    AuthorityProtocol::take_cap,
))
    ensures
        result.0.wf(),
        result.0.slot() == slot,
        result.0.auth_id() == auth_id,
        result.0.phase_value() == 0int,
        result.1.instance_id() == result.0.id(),
        result.2.instance_id() == result.0.id(),
{
    // Instance::new returns the variable token plus Option-wrapped tokens for
    // each `sharding(option)` field.
    let tracked (Tracked(inst), Tracked(phase), Tracked(pub_cap_opt), Tracked(take_cap_opt)) =
        AuthorityProtocol::Instance::new(slot, auth_id, Option::None);
    let tracked pub_cap = pub_cap_opt.tracked_unwrap();
    let tracked take_cap = take_cap_opt.tracked_unwrap();
    let tracked authority_inst = AuthorityInstance { inst, phase };
    (authority_inst, pub_cap, take_cap)
}

// ===========================================================================
// Option B: split instance / phase, with phase routed as a first-class token.
// ===========================================================================
//
// The `Instance` handle is duplicable and constant — it stays in the cell.
// The `phase` token is linear (exactly one) and must MOVE from publisher to
// taker; it travels through a `GhostOneShot<phase>`.  `do_publish` / `do_take`
// drive the real SM transitions taking `phase` as an *argument* (not `&mut
// self`), so the cell can run them from `&self` while the single phase token
// flows through the channel.
/// Create a fresh protocol instance with the `phase` token returned separately
/// (so it can be routed independently of the cell).
pub proof fn new_authority_split(slot: (ObjId, SeqNum), auth_id: int) -> (tracked result: (
    AuthorityProtocol::Instance,
    AuthorityProtocol::phase,
    AuthorityProtocol::publish_cap,
    AuthorityProtocol::take_cap,
))
    ensures
        result.0.slot() == slot,
        result.0.auth_id() == auth_id,
        result.1.instance_id() == result.0.id(),
        result.1.value() is Pending,
        result.2.instance_id() == result.0.id(),
        result.3.instance_id() == result.0.id(),
{
    let tracked (Tracked(inst), Tracked(phase), Tracked(pub_cap_opt), Tracked(take_cap_opt)) =
        AuthorityProtocol::Instance::new(slot, auth_id, Option::None);
    let tracked pub_cap = pub_cap_opt.tracked_unwrap();
    let tracked take_cap = take_cap_opt.tracked_unwrap();
    (inst, phase, pub_cap, take_cap)
}

/// Publisher deposit, driven from a shared `&Instance`.  Flips `phase`
/// `Pending → Ready` and deposits `permit` into the SM's authority storage,
/// consuming the one-shot `publish_cap`.
pub proof fn do_publish(
    tracked inst: &AuthorityProtocol::Instance,
    tracked phase: &mut AuthorityProtocol::phase,
    tracked publish_cap: AuthorityProtocol::publish_cap,
    tracked permit: WritePermit,
)
    requires
        old(phase).instance_id() == inst.id(),
        old(phase).value() is Pending,
        publish_cap.instance_id() == inst.id(),
        permit.wf(),
        permit.obj == inst.slot().0,
        permit.version() == inst.slot().1,
        permit.auth_id == inst.auth_id(),
    ensures
        phase.instance_id() == inst.id(),
        phase.value() is Ready,
{
    inst.publish(permit, phase, permit, publish_cap);
}

/// Taker withdraw, driven from a shared `&Instance`.  Consumes the `Ready`
/// `phase` token and the one-shot `take_cap`, and withdraws the deposited
/// `WritePermit`.  The returned permit's well-formedness, slot, version, and
/// authority id are *proven* from the SM `wf_authority_content` invariant.
pub proof fn do_take(
    tracked inst: &AuthorityProtocol::Instance,
    tracked phase: AuthorityProtocol::phase,
    tracked take_cap: AuthorityProtocol::take_cap,
) -> (tracked permit: WritePermit)
    requires
        phase.instance_id() == inst.id(),
        phase.value() is Ready,
        take_cap.instance_id() == inst.id(),
    ensures
        permit.wf(),
        permit.obj == inst.slot().0,
        permit.version() == inst.slot().1,
        permit.auth_id == inst.auth_id(),
{
    let tracked mut phase = phase;
    inst.take(&mut phase, take_cap)
}

} // verus!
