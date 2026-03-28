// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Runtime ↔ Ghost Model Correspondence
//!
//! This module documents the structural correspondence between the executable
//! Tokio runtime (`unverified_rt/`) and the Verus ghost proofs (`framework/`).
//! It is not machine-checked — the runtime is plain Rust while the proofs are
//! Verus — and it should be read as documentation for the unverified
//! implementation, not as part of the verified-implementation claim.
//!
//! In this repository's naming:
//!
//! - `verified_rt/` is the verified implementation
//! - `unverified_rt/` is the unverified implementation
//!
//! This module therefore makes the trust boundary explicit for the unverified
//! Tokio path.
//!
//! # Architecture
//!
//! ```text
//! ┌──────────────────────────────────────────────────────────┐
//! │  Runtime (Tokio)                                        │
//! │                                                         │
//! │  VersionedDependencyController  ←→  VDC model           │
//! │    .get_prior_dependency_and_update  ←→  register_task  │
//! │    .remove_dependency           ←→  (no ghost op)       │
//! │                                                         │
//! │  spawn_task                     ←→  worker lifecycle    │
//! │    1. await prior Notify        ←→  wait on signals     │
//! │    2. execute body              ←→  (business logic)    │
//! │    3. notify_one successors     ←→  notify successors   │
//! └──────────────────────────────────────────────────────────┘
//!
//! ┌──────────────────────────────────────────────────────────┐
//! │  Ghost Model (Verus)                                    │
//! │                                                         │
//! │  framework/boundary.rs         advance_head, commute    │
//! │  framework/ghost_state.rs      DepState                 │
//! │  framework/concurrent_ghost.rs WritePermit, ObjInvariant│
//! │  framework/concurrent_boundary.rs commit_effects_concurrent │
//! │  framework/refinement.rs       abstraction, determinism │
//! └──────────────────────────────────────────────────────────┘
//! ```
//!
//! # Data Structure Correspondence
//!
//! | Runtime type                        | Ghost type              | Notes                              |
//! |-------------------------------------|-------------------------|-------------------------------------|
//! | `DashMap<(ObjId,SeqNum), TaskEntry>` | VDC model `registered: Map<ObjId,SeqNum>` | Runtime tracks per-slot; ghost tracks per-object high-water mark |
//! | `Arc<Notify>`                       | `WritePermit` (linear token) | Runtime uses async signaling; ghost uses linear per-object permits |
//! | task body return                    | `commit_effects_concurrent` | Runtime ordering is structural (sequential async); ghost uses per-object invariants |
//!
//! # Protocol Invariants
//!
//! 1. **Unique task IDs**: Each `TaskID` must be used exactly once across
//!    all `spawn_task` calls sharing a controller.
//!    Enforcement:
//!    - **Allocator**: `VersionedDependencyController::next_task_id()` returns
//!      monotonically increasing IDs, guaranteeing uniqueness for callers
//!      that use it.
//!    - **Debug check**: In debug builds, `get_prior_dependency_and_update`
//!      panics on duplicate task IDs, catching violations early.
//!    - **External IDs**: Callers supplying their own IDs (not from the
//!      allocator) must guarantee uniqueness themselves.
//!
//! 2. **Dependency resolution before execution**: A task's body runs only
//!    after all `prior_notify.notified().await` calls complete. In the ghost
//!    model, this corresponds to all per-object write permits being available.
//!
//! 3. **Commit-before-signal ordering**: The task body completes before
//!    `notify_one()` is called. This is structurally guaranteed by sequential
//!    execution within the `async` block. In the ghost model, this is enforced
//!    by `WritePermit` linearity — successors cannot proceed until the
//!    predecessor's commit advances the per-object version.
//!
//! 4. **Version monotonicity**: `get_prior_dependency_and_update` increments
//!    per-object versions by exactly 1 (`seq_num.next()`), matching
//!    `advance_head`'s `head_version(head, obj).next_spec()`.
//!
//! # Trust Boundary
//!
//! The following operations are **verified** (machine-checked by Verus):
//! - `commit_effects_concurrent` (framework/concurrent_boundary.rs)
//! - `commit_one` (framework/concurrent_boundary.rs)
//! - `lemma_advance_head_commutes` (framework/boundary.rs)
//! - `lemma_advance_write_permits_refines_head` (framework/concurrent_refinement.rs)
//! - `theorem_deterministic_execution` (framework/refinement.rs)
//!
//! The following operations are **trusted** (modeled with `external_body`):
//! - VDC registration — models DashMap registration
//! - Signal wait — models async Notify await
//! - `StoreHandle.apply` — delegates to user `CommitStore`
//!
//! The runtime ↔ ghost correspondence itself is **structural** (this document):
//! - The async block in `spawn_task` follows the same sequencing as the
//!   verified worker lifecycle
//! - Version arithmetic matches (`next()` ↔ `next_spec()`)
