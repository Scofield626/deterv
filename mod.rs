// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verified Deterministic Execution
//!
//! Two-layer architecture:
//!   1. Framework (framework/, reusable, mechanism-agnostic)
//!      - types          — ObjId, SeqNum, TaskId
//!      - ghost_state    — DepState, Permit, resolved
//!      - store          — trusted runtime store abstraction
//!      - boundary       — commit_effects contract + monotonicity
//!      - sequential_model — Transaction, ExecutionState
//!      - refinement     — Abstraction (direct projection), lifting, determinism theorem
//!
//!   2. Concrete implementations (sync/)
//!      - tracked/       — plain tracked ghost structs
//!      - tokenized/     — tokenized_state_machine (CommitSM)
//!      - pessimistic/   — Permit construction, lifecycle, runtime adapters, harness
//!
//!   3. Verified runtime (verified_rt/)
//!      - signal         — TrustedNotify (Mutex+Condvar blocking, one-shot signal)
//!      - vdc            — TrustedVdc (DashMap sharded dependency controller)
//!      - pool           — TrustedPool, PoolHandle (crossbeam-channel thread pool)
//!      - task           — spawn_task_verified (pool-based lifecycle)
// Framework
pub mod framework;

// Concrete implementations
pub mod sync;

// Verified runtime (Verus-world, vstd::thread-based)
pub mod verified_rt;
