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
//! | phase   | publish_cap | published | take_cap | authority |
//! |---------|-------------|-----------|----------|-----------|
//! | Pending | Some        | false     | Some     | None      |
//! | Ready   | None        | true      | Some     | Some(p)   |
//! | Taken   | None        | true      | None     | None      |
//!
//! `begin_wait` clears the take flag and issues the cell's one wait ticket.
//! The transitions, their wrappers, and the cell's atomic ready bit are verified.
//! Tokio notification remains a trusted wakeup mechanism, with no authority to
//! create permits. Scheduling and notification delivery are separate progress assumptions.
use verus_state_machines_macros::tokenized_state_machine;

use crate::framework::permissions::Permit;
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

        /// Authority id matching the `Permit` that will be published.
        #[sharding(constant)]
        pub auth_id: AuthorityId,

        /// Explicit lifecycle phase.
        #[sharding(variable)]
        pub phase: AuthorityPhase,

        /// The permit held in the cell.  Present iff the publisher has
        /// deposited it and the taker has not yet withdrawn it.
        #[sharding(storage_option)]
        pub authority: Option<Permit>,

        /// Set by `publish`; its persistent token is a receipt's evidence of publication.
        #[sharding(persistent_bool)]
        pub published: bool,

        /// One-shot publish authority.  Starts `Some`; consumed by `publish`.
        #[sharding(option)]
        pub publish_cap: Option<()>,

        /// One-shot take authority.  Starts `Some(true)`; `begin_wait` clears
        /// the flag, and `take` consumes it.
        #[sharding(option)]
        pub take_cap: Option<bool>,

        /// The single permission to await this cell's wakeup.
        #[sharding(option)]
        pub wait_ticket: Option<()>,

        /// The single permission to create this cell's wakeup.
        #[sharding(option)]
        pub wakeup_cap: Option<()>,
    }

    // -------------------------------------------------------------------------
    // Initialisation
    // -------------------------------------------------------------------------

    init! {
        new(slot: (ObjId, SeqNum), auth_id: AuthorityId) {
            init slot        = slot;
            init auth_id     = auth_id;
            init phase       = AuthorityPhase::Pending;
            init authority   = Option::None;
            init published   = false;
            init publish_cap = Option::Some(());
            init take_cap    = Option::Some(true);
            init wait_ticket = Option::None;
            init wakeup_cap  = Option::Some(());
        }
    }

    // -------------------------------------------------------------------------
    // Transitions
    // -------------------------------------------------------------------------

    /// Publisher deposits the permit.  Consumes the `publish_cap` token.
    transition! {
        publish(p: Permit) {
            // The publish capability proves the slot is still pending.
            remove publish_cap -= Some(());
            assert pre.phase is Pending;
            // Permit must be well-formed and match this slot.
            require p.wf();
            require p.obj    == pre.slot.0;
            require p.version() == pre.slot.1;
            require p.auth_id   == pre.auth_id;

            update phase        = AuthorityPhase::Ready;
            deposit authority   += Some(p);
            add published (union)= true;
        }
    }

    /// The taker obtains its one wait ticket.
    transition! {
        begin_wait() {
            remove take_cap -= Some(true);
            add take_cap += Some(false);
            add wait_ticket += Some(());
        }
    }

    /// Taker withdraws the permit.  Consumes the `take_cap` token.
    ///
    /// The `wf_phase_storage` invariant proves `authority is Some` given that
    /// `phase == Ready` (enforced directly by the transition precondition).
    transition! {
        take() {
            require pre.phase is Ready;
            remove take_cap -= Some(let _);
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

    /// A published cell whose permit is not taken is ready.
    property! {
        published_is_ready() {
            have published >= true;
            have take_cap >= Some(let _);
            assert pre.phase is Ready;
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

    /// The published flag records that the slot left `Pending`.
    #[invariant]
    pub fn wf_published(&self) -> bool {
        self.published <==> !(self.phase is Pending)
    }

    /// The ticket exists only after `begin_wait` clears the take flag.
    #[invariant]
    pub fn wf_ticket(&self) -> bool {
        self.take_cap == Some(true) ==> self.wait_ticket is None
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
    fn new_inductive(post: Self, slot: (ObjId, SeqNum), auth_id: AuthorityId) {
        // post: phase=Pending, published=false, publish_cap=Some, take_cap=Some(true), wait_ticket=None, authority=None
        // The phase-shape invariants hold by direct evaluation.
        // wf_authority_content: None is Some ==> ...  (vacuously true) ✓
    }

    #[inductive(publish)]
    fn publish_inductive(pre: Self, post: Self, p: Permit) {
        // pre.phase=Pending, so pre.publish_cap is Some and pre.take_cap is Some.
        assert(pre.publish_cap is Some);
        assert(pre.take_cap is Some);
        // post: phase=Ready, publish_cap=None, take_cap=Some, authority=Some(p)
        // The phase-shape invariants follow by direct evaluation.
        // wf_authority_content: Some(p) is Some ==> p.wf() && p.obj==slot.0 && ...
        //   follows from transition requires ✓
    }

    #[inductive(begin_wait)]
    fn begin_wait_inductive(pre: Self, post: Self) {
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

// The `Instance` handle is duplicable and constant; it stays in the cell.
// The linear `phase` token stays in the cell's atomic invariant.
// `do_publish` / `do_take` take `phase` as an argument, so the cell can run
// them from `&self` inside its atomic steps.
/// Create a fresh protocol instance with the `phase` token returned separately,
/// so the cell can store it in its atomic invariant.
pub proof fn new_authority_split(slot: (ObjId, SeqNum), auth_id: AuthorityId) -> (tracked result: (
    AuthorityProtocol::Instance,
    AuthorityProtocol::phase,
    AuthorityProtocol::publish_cap,
    AuthorityProtocol::take_cap,
    AuthorityProtocol::wakeup_cap,
))
    ensures
        result.0.slot() == slot,
        result.0.auth_id() == auth_id,
        result.1.instance_id() == result.0.id(),
        result.1.value() is Pending,
        result.2.instance_id() == result.0.id(),
        result.3.instance_id() == result.0.id(),
        result.3.value(),
        result.4.instance_id() == result.0.id(),
{
    let tracked (
        Tracked(inst),
        Tracked(phase),
        Tracked(_published),
        Tracked(pub_cap_opt),
        Tracked(take_cap_opt),
        Tracked(_wait_ticket),
        Tracked(wakeup_cap_opt),
    ) = AuthorityProtocol::Instance::new(slot, auth_id, Option::None);
    let tracked pub_cap = pub_cap_opt.tracked_unwrap();
    let tracked take_cap = take_cap_opt.tracked_unwrap();
    let tracked wakeup_cap = wakeup_cap_opt.tracked_unwrap();
    (inst, phase, pub_cap, take_cap, wakeup_cap)
}

/// Publisher deposit, driven from a shared `&Instance`.  Flips `phase`
/// `Pending → Ready`, deposits `permit` into the SM's authority storage,
/// consumes the one-shot `publish_cap`, and returns the `published` token.
pub proof fn do_publish(
    tracked inst: &AuthorityProtocol::Instance,
    tracked phase: &mut AuthorityProtocol::phase,
    tracked publish_cap: AuthorityProtocol::publish_cap,
    tracked permit: Permit,
) -> (tracked published: AuthorityProtocol::published)
    requires
        old(phase).instance_id() == inst.id(),
        publish_cap.instance_id() == inst.id(),
        permit.wf(),
        permit.obj == inst.slot().0,
        permit.version() == inst.slot().1,
        permit.auth_id == inst.auth_id(),
    ensures
        phase.instance_id() == inst.id(),
        phase.value() is Ready,
        published.instance_id() == inst.id(),
{
    inst.publish(permit, phase, permit, publish_cap)
}

/// Taker withdraw, driven from a shared `&Instance`.  Moves the `phase` token
/// from `Ready` to `Taken`, consumes the one-shot `take_cap`, and withdraws the deposited
/// `Permit`.  The returned permit's well-formedness, slot, version, and
/// authority id are *proven* from the SM `wf_authority_content` invariant.
pub proof fn do_take(
    tracked inst: &AuthorityProtocol::Instance,
    tracked phase: &mut AuthorityProtocol::phase,
    tracked take_cap: AuthorityProtocol::take_cap,
) -> (tracked permit: Permit)
    requires
        old(phase).instance_id() == inst.id(),
        old(phase).value() is Ready,
        take_cap.instance_id() == inst.id(),
    ensures
        phase.instance_id() == inst.id(),
        phase.value() is Taken,
        permit.wf(),
        permit.obj == inst.slot().0,
        permit.version() == inst.slot().1,
        permit.auth_id == inst.auth_id(),
{
    inst.take(phase, take_cap)
}

} // verus!
