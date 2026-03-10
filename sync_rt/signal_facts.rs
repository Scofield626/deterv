// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Persistent committed-fact protocol for cross-task signal handoff.
//!
//! This module keeps the entire signal-fact story in one place:
//! - `SignalFactSM` stores the committed-version facts
//! - `SignalFactCtx` mirrors `DepState.head` and summarizes committed keys
//! - the lifecycle uses that summary to discharge waited dependencies
use crate::framework::boundary::advance_head;
use crate::framework::ghost_state::{resolved, DepState};
use crate::framework::types::*;
use crate::sync_rt::vdc::{SyncRtWaitWitnessBatch, WaitWitness};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;
use vstd::state_machine_internal::*;

verus! {

tokenized_state_machine!(
    SignalFactSM {
        fields {
            #[sharding(variable)]
            pub head: Map<ObjId, SeqNum>,

            #[sharding(persistent_map)]
            pub committed: Map<(ObjId, SeqNum), ()>,
        }

        #[invariant]
        pub spec fn inv(&self) -> bool {
            forall |pair: (ObjId, SeqNum)|
                self.committed.contains_key(pair)
                ==> self.head.contains_key(pair.0)
                    && self.head[pair.0].value >= pair.1.value
        }

        init!{
            initialize(init_head: Map<ObjId, SeqNum>) {
                init head = init_head;
                init committed = Map::empty();
            }
        }

        transition!{
            record_committed(obj: ObjId, ver: SeqNum) {
                require(pre.head.contains_key(obj));
                require(pre.head[obj].value >= ver.value);
                add committed (union)= [(obj, ver) => ()];
            }
        }

        transition!{
            advance_head_transition(writes: Set<ObjId>) {
                require(forall |obj: ObjId|
                    writes.contains(obj) && pre.head.contains_key(obj)
                    ==> pre.head[obj].value < u64::MAX
                );
                update head = advance_head(pre.head, writes);
            }
        }

        property!{
            committed_implies_head(key: (ObjId, SeqNum)) {
                have committed >= [key => ()];
                assert pre.head.contains_key(key.0);
                assert pre.head[key.0].value >= key.1.value;
            }
        }

        #[inductive(initialize)]
        fn initialize_preserves_inv(post: Self, init_head: Map<ObjId, SeqNum>) {
        }

        #[inductive(record_committed)]
        fn record_committed_preserves_inv(
            pre: Self,
            post: Self,
            obj: ObjId,
            ver: SeqNum,
        ) {
        }

        #[inductive(advance_head_transition)]
        fn advance_head_transition_preserves_inv(
            pre: Self,
            post: Self,
            writes: Set<ObjId>,
        ) {
            assert forall |pair: (ObjId, SeqNum)|
                post.committed.contains_key(pair)
            implies
                post.head.contains_key(pair.0)
                && post.head[pair.0].value >= pair.1.value
            by {
                let (obj, ver) = pair;
                assert(pre.committed.contains_key(pair));
                assert(pre.head.contains_key(obj));
                assert(pre.head[obj].value >= ver.value);
                if writes.contains(obj) {
                    assert(post.head[obj].value >= pre.head[obj].value);
                } else {
                    assert(post.head[obj] == pre.head[obj]);
                }
            }
        }
    }
);

/// Context for the signal-fact protocol. The lifecycle proof holds this
/// alongside `DepState` and keeps `head` in sync.
pub tracked struct SignalFactCtx {
    pub tracked inst: SignalFactSM::Instance,
    pub tracked head_tok: SignalFactSM::head,
    pub ghost committed_keys: Set<(ObjId, SeqNum)>,
}

pub open spec fn signal_fact_ctx_coherent(ctx: SignalFactCtx) -> bool {
    ctx.head_tok.instance_id() == ctx.inst.id()
}

pub open spec fn signal_fact_ctx_sound(ctx: SignalFactCtx) -> bool {
    &&& signal_fact_ctx_coherent(ctx)
    &&& forall|key: (ObjId, SeqNum)|
        ctx.committed_keys.contains(key) ==> ctx.head_tok.value().contains_key(key.0)
            && ctx.head_tok.value()[key.0].value >= key.1.value
}

pub open spec fn signal_fact_ctx_tracks(ctx: SignalFactCtx, dep_state: DepState) -> bool {
    &&& signal_fact_ctx_sound(ctx)
    &&& ctx.head_tok.value() == dep_state.head
}

pub proof fn signal_fact_init(dep_state: &DepState) -> (tracked ctx: SignalFactCtx)
    ensures
        signal_fact_ctx_tracks(ctx, *dep_state),
{
    let tracked (Tracked(inst), Tracked(head_tok), Tracked(_committed_tok)) =
        SignalFactSM::Instance::initialize(dep_state.head);
    SignalFactCtx { inst, head_tok, committed_keys: Set::empty() }
}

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
    ctx.inst.committed_implies_head(token.key(), &ctx.head_tok, token);
}

pub open spec fn committed_keys_match_wait_witnesses(
    committed_keys: Set<(ObjId, SeqNum)>,
    wait_witnesses: Map<ObjId, WaitWitness>,
) -> bool {
    forall|obj: ObjId|
        wait_witnesses.dom().contains(obj) ==> committed_keys.contains(
            (obj, wait_witnesses[obj].ver),
        )
}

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
