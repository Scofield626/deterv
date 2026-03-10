// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Tokenized state machine for persistent committed-fact tracking.
//!
//! `SignalFactSM` maintains `head` (mirroring `DepState.head`) and
//! `committed` (a `persistent_map` of committed `(ObjId, SeqNum)`
//! pairs).  See `signal_protocol.rs` for the wrapper API and design
//! rationale.
use crate::framework::boundary::advance_head;
use crate::framework::types::*;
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

        /// Every committed pair is dominated by `head`.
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

        /// Record one committed (obj, ver) pair.  Called once per
        /// written object after `advance_head` is reflected.
        transition!{
            record_committed(obj: ObjId, ver: SeqNum) {
                require(pre.head.contains_key(obj));
                require(pre.head[obj].value >= ver.value);
                add committed (union)= [(obj, ver) => ()];
            }
        }

        /// Advance head for a write set.  Called once per commit,
        /// before the per-object `record_committed` calls.
        transition!{
            advance_head_transition(writes: Set<ObjId>) {
                require(forall |obj: ObjId|
                    writes.contains(obj) && pre.head.contains_key(obj)
                    ==> pre.head[obj].value < u64::MAX
                );
                update head = advance_head(pre.head, writes);
            }
        }

        /// Property: a committed key implies head dominance.
        /// `assert` statements become postconditions (ensures) on the
        /// generated proof method, proved from the SM invariant.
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
            // New entry: pre.head[obj] >= ver (from require)
            // Existing entries: unchanged, invariant from pre
        }

        #[inductive(advance_head_transition)]
        fn advance_head_transition_preserves_inv(
            pre: Self,
            post: Self,
            writes: Set<ObjId>,
        ) {
            let new_head = advance_head(pre.head, writes);

            assert forall |pair: (ObjId, SeqNum)|
                post.committed.contains_key(pair)
            implies
                post.head.contains_key(pair.0)
                && post.head[pair.0].value >= pair.1.value
            by {
                let (obj, ver) = pair;
                // pair was in pre.committed (committed unchanged)
                assert(pre.committed.contains_key(pair));
                assert(pre.head.contains_key(obj));
                assert(pre.head[obj].value >= ver.value);
                if writes.contains(obj) {
                    // head[obj] advanced: new_head[obj] >= pre.head[obj]
                    assert(post.head[obj].value >= pre.head[obj].value);
                } else {
                    assert(post.head[obj] == pre.head[obj]);
                }
            }
        }
    }
);

} // verus!
