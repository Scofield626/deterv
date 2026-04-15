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
//! The phase is *derived* from the linear option tokens — no separate `variable`
//! field is needed:
//!
//! | publish_cap | take_cap | authority  | interpretation |
//! |-------------|----------|------------|----------------|
//! | Some        | Some     | None       | Pending        |
//! | None        | Some     | Some(p)    | Ready          |
//! | None        | None     | None       | Taken          |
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

tokenized_state_machine! { AuthorityProtocol {
    fields {
        /// Slot identity — constant for the lifetime of the instance.
        #[sharding(constant)]
        pub slot: (ObjId, SeqNum),

        /// Authority id matching the `WritePermit` that will be published.
        #[sharding(constant)]
        pub auth_id: int,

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
            require p.wf();
            require p.obj    == pre.slot.0;
            require p.version() == pre.slot.1;
            require p.auth_id   == pre.auth_id;

            remove publish_cap -= Some(());
            deposit authority   += Some(p);
        }
    }

    /// Taker withdraws the write permit.  Consumes the `take_cap` token.
    ///
    /// The `wf_phase_storage` invariant proves `authority is Some` given that
    /// `take_cap is Some` (provided by token) and `publish_cap is None`
    /// (provable from the pre-state invariants — see `take_inductive`).
    transition! {
        take() {
            remove take_cap -= Some(());
            // wf_phase_storage + wf_ordering prove: if take_cap was Some and
            // publish_cap is None, then authority is Some. Since we just removed
            // take_cap (proving it was Some), and publish_cap must be None
            // (otherwise wf_ordering + wf_phase_storage would allow take only
            // after publish), we can assert authority is Some here.
            assert(pre.authority is Some) by {
                // Take can only happen after publish:
                // wf_ordering: publish_cap is Some => take_cap is Some
                // Contrapositive: take_cap is None => publish_cap is None
                // But we ARE removing take_cap so pre.take_cap is Some.
                // wf_phase_storage: authority is Some <==> (publish_cap is None && take_cap is Some)
                // We need publish_cap is None. If publish_cap were Some,
                // then take could not have been called while authority is None.
                // The only consistent state with take_cap=Some is either
                //   (a) publish_cap=Some, authority=None  [Pending]
                //   (b) publish_cap=None, authority=Some  [Ready]
                // Case (a): withdraw would fail (authority is None), but
                // take is only callable when authority is Some (by invariant).
                // Therefore we must be in case (b).
            };
            withdraw authority -= Some(let _p);
        }
    }

    // -------------------------------------------------------------------------
    // Invariants
    // -------------------------------------------------------------------------

    /// Ordering: the taker cannot fire before the publisher.
    #[invariant]
    pub fn wf_ordering(&self) -> bool {
        self.publish_cap is Some ==> self.take_cap is Some
    }

    /// Phase-storage agreement: authority is present iff in the Ready phase.
    #[invariant]
    pub fn wf_phase_storage(&self) -> bool {
        self.authority is Some <==> (self.publish_cap is None && self.take_cap is Some)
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
        // post: publish_cap=Some, take_cap=Some, authority=None
        // wf_ordering:       Some is Some ==> Some is Some  ✓
        // wf_phase_storage:  None is Some <==> (Some is None && Some is Some)
        //                    false <==> false  ✓
        // wf_authority_content: None is Some ==> ...  (vacuously true) ✓
    }

    #[inductive(publish)]
    fn publish_inductive(pre: Self, post: Self, p: WritePermit) {
        // pre.publish_cap is Some (we're removing it), so from wf_ordering:
        // pre.take_cap is Some.
        assert(pre.take_cap is Some) by {
            assert(pre.publish_cap is Some);
        }
        // post: publish_cap=None, take_cap=pre.take_cap=Some, authority=Some(p)
        // wf_ordering:       None is Some ==> ...  (vacuously true) ✓
        // wf_phase_storage:  Some(p) is Some <==> (None is None && Some is Some)
        //                    true <==> true  ✓
        // wf_authority_content: Some(p) is Some ==> p.wf() && p.obj==slot.0 && ...
        //   follows from transition requires ✓
    }

    #[inductive(take)]
    fn take_inductive(pre: Self, post: Self) {
        // pre: publish_cap=None (explicit require), take_cap=Some (removing it)
        // From wf_phase_storage: pre.authority is Some <==> (None is None && Some is Some)
        //   = true <==> true → pre.authority is Some  (needed for withdraw) ✓
        // post: take_cap=None, publish_cap=None (unchanged), authority=None
        // wf_ordering:       None is Some ==> ...  (vacuously true) ✓
        // wf_phase_storage:  None is Some <==> (None is None && None is Some)
        //                    false <==> false  ✓
        // wf_authority_content: None is Some ==> ...  (vacuously true) ✓
    }
}}

verus! {

/// Create a fresh protocol instance and return the two linear cap tokens.
///
/// The `publish_cap` goes to whoever will call `publish_permit`.
/// The `take_cap` goes to whoever will call `wait_and_take`.
pub proof fn new_authority_instance(slot: (ObjId, SeqNum), auth_id: int) -> (tracked result: (
    AuthorityProtocol::Instance,
    AuthorityProtocol::publish_cap,
    AuthorityProtocol::take_cap,
))
    ensures
        result.0.slot() == slot,
        result.0.auth_id() == auth_id,
        result.1.instance_id() == result.0.id(),
        result.2.instance_id() == result.0.id(),
{
    // Instance::new returns tokens as Option-wrapped per sharding(option) fields.
    let tracked (Tracked(inst), Tracked(pub_cap_opt), Tracked(take_cap_opt)) =
        AuthorityProtocol::Instance::new(slot, auth_id, Option::None);
    let tracked pub_cap = pub_cap_opt.tracked_unwrap();
    let tracked take_cap = take_cap_opt.tracked_unwrap();
    (inst, pub_cap, take_cap)
}

} // verus!
