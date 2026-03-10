// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Persistent committed-fact protocol for cross-task signal handoff.
//!
//! `SignalFactSM` is a small VerusSync tokenized state machine whose sole
//! purpose is to bridge the gap between a per-slot "signaled" observation
//! and the global ghost predicate `resolved(dep_state, obj, ver)`.
//!
//! # Design
//!
//! The state machine maintains two fields:
//!
//! | Field | Sharding | Purpose |
//! |-------|----------|---------|
//! | `head` | `variable` | Mirrors `DepState.head` — the lifecycle proof keeps this token in sync |
//! | `committed` | `persistent_map` | Permanent record of committed `(ObjId, SeqNum)` pairs |
//!
//! **Invariant:** every committed pair `(obj, ver)` is dominated by `head`:
//!
//! ```text
//! committed[(obj, ver)] ==> head[obj] >= ver
//! ```
//!
//! The single transition `commit_and_record` advances `head` (via
//! `advance_head`) and inserts the new committed versions.  Because
//! `committed` uses `persistent_map`, the tokens it produces are `Copy` —
//! a single committed predecessor can unblock an arbitrary number of
//! successor tasks without linear-token bookkeeping.
//!
//! # How it eliminates `await_one_signal_fact_proof`
//!
//! 1. Predecessor lifecycle: after `commit_and_prove`, calls
//!    `commit_and_record` → receives `Copy` persistent tokens for each
//!    written `(obj, new_ver)`.
//! 2. Those tokens are passed (directly in the proof, or through the
//!    `SyncNotify` atomic ghost state) to the successor lifecycle.
//! 3. Successor lifecycle: holds the persistent token for `(obj, ver)`.
//!    Combined with the invariant (`head[obj] >= ver`) and the fact that
//!    the `head` token tracks `dep_state.head`, derives
//!    `dep_state.head[obj] >= ver` → `resolved(dep_state, obj, ver)`.
//!
//! No trusted bridge is needed on this path.
//!
//! # Connection to `verus_wisdom.md`
//!
//! This design follows several patterns from the wisdom synthesis:
//!
//! - **VerusSync persistent_map (§1):** tokens are `Copy`, matching the
//!   read-many / fan-out nature of signal observation.
//! - **Deposit/guard pattern (§2):** the persistent token acts as a
//!   proof-level guard that any reader can obtain.
//! - **Ghost state mirrors physical state (§11.4):** the SM `head` field
//!   directly mirrors `DepState.head`.
//! - **Separate sequential and concurrent reasoning (§11.1):** most
//!   proof obligations remain sequential; the persistent token is the
//!   only cross-task artifact.
use super::signal_fact_sm::SignalFactSM;
use super::vdc::{SyncRtWaitWitnessBatch, WaitWitness};
use crate::framework::boundary::advance_head;
use crate::framework::ghost_state::{resolved, DepState};
use crate::framework::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

// =========================================================================
// Wrapper API
// =========================================================================
/// Context for the signal-fact protocol.  The lifecycle proof holds
/// this alongside `DepState` and keeps `head` in sync.
pub tracked struct SignalFactCtx {
    pub tracked inst: SignalFactSM::Instance,
    pub tracked head_tok: SignalFactSM::head,
    pub ghost committed_keys: Set<(ObjId, SeqNum)>,
}

/// All tokens belong to the same instance.
pub open spec fn signal_fact_ctx_coherent(ctx: SignalFactCtx) -> bool {
    ctx.head_tok.instance_id() == ctx.inst.id()
}

/// The wrapper-level committed-key summary is sound with respect to the
/// tracked head token.
pub open spec fn signal_fact_ctx_sound(ctx: SignalFactCtx) -> bool {
    &&& signal_fact_ctx_coherent(ctx)
    &&& forall|key: (ObjId, SeqNum)|
        ctx.committed_keys.contains(key) ==> ctx.head_tok.value().contains_key(key.0)
            && ctx.head_tok.value()[key.0].value >= key.1.value
}

/// The SM head matches dep_state.head.
pub open spec fn signal_fact_ctx_tracks(ctx: SignalFactCtx, dep_state: DepState) -> bool {
    &&& signal_fact_ctx_sound(ctx)
    &&& ctx.head_tok.value() == dep_state.head
}

/// Create a fresh protocol instance matching the current dep_state.
pub proof fn signal_fact_init(dep_state: &DepState) -> (tracked ctx: SignalFactCtx)
    ensures
        signal_fact_ctx_tracks(ctx, *dep_state),
{
    let tracked (Tracked(inst), Tracked(head_tok), Tracked(_committed_tok)) =
        SignalFactSM::Instance::initialize(dep_state.head);
    SignalFactCtx { inst, head_tok, committed_keys: Set::empty() }
}

/// Advance the protocol head for a write set.  Called once per commit.
pub proof fn signal_fact_advance_head(
    tracked ctx: &mut SignalFactCtx,
    writes: Set<ObjId>,
    dep_state_before: DepState,
    dep_state_after: &DepState,
)
    requires
        signal_fact_ctx_tracks(*old(ctx), dep_state_before),
        dep_state_after.head == advance_head(dep_state_before.head, writes),
        forall|obj: ObjId|
            writes.contains(obj) && dep_state_before.head.contains_key(obj)
                ==> dep_state_before.head[obj].value < u64::MAX,
    ensures
        signal_fact_ctx_tracks(*ctx, *dep_state_after),
        ctx.inst.id() == old(ctx).inst.id(),
        ctx.committed_keys == old(ctx).committed_keys,
{
    ctx.inst.advance_head_transition(writes, &mut ctx.head_tok);
}

/// Record one committed `(obj, ver)` pair and get a persistent token.
/// Called once per written object after `signal_fact_advance_head`.
pub proof fn signal_fact_record_committed(
    tracked ctx: &mut SignalFactCtx,
    obj: ObjId,
    ver: SeqNum,
) -> (tracked token: SignalFactSM::committed)
    requires
        signal_fact_ctx_sound(*old(ctx)),
        old(ctx).head_tok.value().contains_key(obj),
        old(ctx).head_tok.value()[obj].value >= ver.value,
    ensures
        token.instance_id() == ctx.inst.id(),
        token.key() == (obj, ver),
        signal_fact_ctx_sound(*ctx),
        ctx.inst.id() == old(ctx).inst.id(),
        ctx.head_tok.value() == old(ctx).head_tok.value(),
        ctx.committed_keys == old(ctx).committed_keys.insert((obj, ver)),
{
    let tracked token = ctx.inst.record_committed(obj, ver, &ctx.head_tok);
    ctx.committed_keys = old(ctx).committed_keys.insert((obj, ver));
    assert(signal_fact_ctx_sound(*ctx));
    token
}

/// The core lemma: a persistent committed token implies `resolved`.
///
/// This is the verified replacement for the former trusted bridge
/// `await_one_signal_fact_proof`.  The argument:
///
/// 1. The persistent token proves `committed[(obj, ver)]` in the SM.
/// 2. The SM invariant guarantees `head[obj] >= ver`.
/// 3. The `head` token proves `head == dep_state.head`.
/// 4. Therefore `dep_state.head[obj] >= ver` → `resolved`.
pub proof fn lemma_committed_token_resolves(
    tracked ctx: &SignalFactCtx,
    tracked token: &SignalFactSM::committed,
    dep_state: &DepState,
)
    requires
        signal_fact_ctx_tracks(*ctx, *dep_state),
        token.instance_id() == ctx.inst.id(),
    ensures
        resolved(*dep_state, token.key().0, token.key().1),
{
    // Use the SM property to derive head[obj] >= ver from the
    // persistent committed token + invariant.
    ctx.inst.committed_implies_head(token.key(), &ctx.head_tok, token);
}

/// One committed key summary matches one sync-rt wait batch.
pub open spec fn committed_keys_match_wait_witnesses(
    committed_keys: Set<(ObjId, SeqNum)>,
    wait_witnesses: Map<ObjId, WaitWitness>,
) -> bool {
    &&& forall|obj: ObjId|
        wait_witnesses.dom().contains(obj) ==> committed_keys.contains(
            (obj, wait_witnesses[obj].ver),
        )
}

/// Fold the context's committed-key summary into resolved wait
/// witnesses.
pub proof fn lemma_signal_fact_ctx_resolves_wait_batch(
    tracked ctx: &SignalFactCtx,
    tracked wait_batch: &SyncRtWaitWitnessBatch,
    dep_state: &DepState,
)
    requires
        signal_fact_ctx_tracks(*ctx, *dep_state),
        committed_keys_match_wait_witnesses(ctx.committed_keys, wait_batch.wait_witnesses),
    ensures
        forall|obj: ObjId|
            wait_batch.wait_witnesses.dom().contains(obj) ==> resolved(
                *dep_state,
                obj,
                wait_batch.wait_witnesses[obj].ver,
            ),
{
    assert forall|obj: ObjId| wait_batch.wait_witnesses.dom().contains(obj) implies resolved(
        *dep_state,
        obj,
        wait_batch.wait_witnesses[obj].ver,
    ) by {
        assert(ctx.committed_keys.contains((obj, wait_batch.wait_witnesses[obj].ver)));
        assert(ctx.head_tok.value().contains_key(obj));
        assert(ctx.head_tok.value()[obj].value >= wait_batch.wait_witnesses[obj].ver.value);
    }
}

} // verus!
