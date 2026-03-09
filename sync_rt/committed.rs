// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Proof-side committed-version tokens for sync-rt wait/signal handoff.
//!
//! This module does not yet wire the tokens through the exec `SyncNotify`
//! path. It provides the verified substrate for that final step:
//! `CommitProof` can be turned into per-object committed-version tokens,
//! those tokens can be matched against wait witnesses, and then used to
//! derive `resolved(...)` without a trusted bridge.
use super::vdc::{SignalObligation, SyncRtSignalWitnessBatch, SyncRtWaitWitnessBatch, WaitWitness};
use crate::framework::ghost_state::{resolved, DepState};
use crate::framework::types::*;
use crate::sync::pessimistic::protocol::CommitProof;
use vstd::map::Map;
use vstd::prelude::*;

verus! {

/// Proof token for one committed object-version pair.
pub tracked struct CommittedVersionToken {
    pub ghost obj: ObjId,
    pub ghost ver: SeqNum,
}

/// Worker-facing batch of committed versions derived from one `CommitProof`.
pub tracked struct SyncRtCommittedVersionBatch {
    pub ghost committed_tokens: Map<ObjId, CommittedVersionToken>,
}

/// The committed-token map matches the successor slots named by one signal batch.
pub open spec fn committed_tokens_match_signal_obligations(
    committed_tokens: Map<ObjId, CommittedVersionToken>,
    signal_obligations: Map<ObjId, SignalObligation>,
) -> bool {
    &&& committed_tokens.dom() =~= signal_obligations.dom()
    &&& forall|obj: ObjId|
        committed_tokens.dom().contains(obj) ==> committed_tokens[obj].obj == obj
            && committed_tokens[obj].ver == signal_obligations[obj].next_ver
}

/// The committed-token map matches the waited versions named by one wait batch.
pub open spec fn committed_tokens_match_wait_witnesses(
    committed_tokens: Map<ObjId, CommittedVersionToken>,
    wait_witnesses: Map<ObjId, WaitWitness>,
) -> bool {
    &&& committed_tokens.dom() =~= wait_witnesses.dom()
    &&& forall|obj: ObjId|
        committed_tokens.dom().contains(obj) ==> committed_tokens[obj].obj == obj
            && committed_tokens[obj].ver == wait_witnesses[obj].ver
}

/// Build per-object committed-version tokens from a signal batch and the
/// corresponding `CommitProof`.
pub proof fn committed_batch_from_signal_batch(
    signal_batch: &SyncRtSignalWitnessBatch,
    tracked proof: &CommitProof,
) -> (tracked batch: SyncRtCommittedVersionBatch)
    requires
        forall|obj: ObjId|
            signal_batch.signal_obligations.dom().contains(obj) ==> proof.new_versions.contains_key(
                obj,
            ) && proof.new_versions[obj] == signal_batch.signal_obligations[obj].next_ver,
    ensures
        committed_tokens_match_signal_obligations(
            batch.committed_tokens,
            signal_batch.signal_obligations,
        ),
{
    let ghost committed_tokens = Map::new(
        |obj: ObjId| signal_batch.signal_obligations.dom().contains(obj),
        |obj: ObjId| CommittedVersionToken { obj: obj, ver: proof.new_versions[obj] },
    );
    let tracked batch = SyncRtCommittedVersionBatch { committed_tokens: committed_tokens };
    assert(committed_tokens_match_signal_obligations(
        batch.committed_tokens,
        signal_batch.signal_obligations,
    ));
    batch
}

/// Reinterpret committed-version tokens named by signal obligations as the
/// exact wait witnesses of a successor task.
pub proof fn lemma_committed_tokens_signal_to_wait(
    committed_tokens: Map<ObjId, CommittedVersionToken>,
    signal_obligations: Map<ObjId, SignalObligation>,
    wait_witnesses: Map<ObjId, WaitWitness>,
)
    requires
        committed_tokens_match_signal_obligations(committed_tokens, signal_obligations),
        signal_obligations.dom() =~= wait_witnesses.dom(),
        forall|obj: ObjId|
            wait_witnesses.dom().contains(obj) ==> signal_obligations[obj].next_ver
                == wait_witnesses[obj].ver,
    ensures
        committed_tokens_match_wait_witnesses(committed_tokens, wait_witnesses),
{
    assert(committed_tokens.dom() =~= wait_witnesses.dom());
    assert forall|obj: ObjId| committed_tokens.dom().contains(obj) implies committed_tokens[obj].obj
        == obj && committed_tokens[obj].ver == wait_witnesses[obj].ver by {
        assert(signal_obligations.dom().contains(obj));
        assert(committed_tokens[obj].obj == obj);
        assert(committed_tokens[obj].ver == signal_obligations[obj].next_ver);
        assert(signal_obligations[obj].next_ver == wait_witnesses[obj].ver);
    }
}

/// One committed-version token directly discharges one waited dependency,
/// provided the current `dep_state` head is at or above the token version.
pub proof fn lemma_committed_token_implies_resolved(
    token: CommittedVersionToken,
    dep_state: &DepState,
)
    requires
        dep_state.head.contains_key(token.obj),
        token.ver.value <= dep_state.head[token.obj].value,
    ensures
        resolved(*dep_state, token.obj, token.ver),
{
}

/// Fold a committed-token batch into resolved wait witnesses.
pub proof fn lemma_committed_batch_resolves_wait_batch(
    committed_batch: &SyncRtCommittedVersionBatch,
    wait_batch: &SyncRtWaitWitnessBatch,
    dep_state: &DepState,
)
    requires
        committed_tokens_match_wait_witnesses(
            committed_batch.committed_tokens,
            wait_batch.wait_witnesses,
        ),
        forall|obj: ObjId|
            committed_batch.committed_tokens.dom().contains(obj) ==> dep_state.head.contains_key(
                obj,
            ) && committed_batch.committed_tokens[obj].ver.value <= dep_state.head[obj].value,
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
        assert(committed_batch.committed_tokens.dom().contains(obj));
        let ghost token = committed_batch.committed_tokens[obj];
        assert(token.obj == obj);
        assert(token.ver == wait_batch.wait_witnesses[obj].ver);
        lemma_committed_token_implies_resolved(token, dep_state);
    }
}

} // verus!
