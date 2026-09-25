// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verified Deterministic Execution
//!
//! Two-layer architecture:
//!   1. Framework (framework/, reusable, mechanism-agnostic)
//!      - types              — ObjId, SeqNum, TaskId
//!      - store              — trusted runtime store abstraction
//!      - boundary           — advance_head, head_version
//!      - concurrent_ghost / concurrent_boundary / concurrent_refinement
//!                           — per-object concurrent commit API
//!      - sequential_model   — Transaction, ExecutionState
//!      - refinement         — abstraction, determinism theorem
//!
//!   2. Verified runtime (verified_rt/)
//!      - signal         — TrustedNotify (Mutex+Condvar blocking, one-shot signal)
//!      - vdc            — TrustedVdc (DashMap sharded dependency controller)
//!      - pool           — TrustedPool, PoolHandle (crossbeam-channel thread pool)
//!      - task           — spawn_task_verified_concurrent (pool-based lifecycle)
// Framework
pub mod framework;

// Verified runtime (Verus-world, crossbeam pool)
pub mod verified_rt;
