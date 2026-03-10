// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verified Deterministic Execution
//!
//! Two-layer architecture:
//!   1. Framework (framework/, reusable, mechanism-agnostic)
//!      - types          — ObjId, SeqNum, TaskId
//!      - ghost_state    — DepState, Permit, resolved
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
//!      - signal         — SyncNotify (AtomicBool spin-wait, one-shot signal)
//!      - vdc            — SyncVdc (RwLock<HashMap> dependency controller)
//!      - pool           — SyncPool, PoolHandle (fixed-size thread pool)
//!      - task           — spawn_task_sync (pool-based lifecycle)
// Framework
pub mod framework;

// Concrete implementations
pub mod sync;

// Verified runtime (Verus-world, vstd::thread-based)
pub mod verified_rt;
