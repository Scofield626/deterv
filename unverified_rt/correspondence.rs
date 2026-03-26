// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Runtime ↔ Ghost Model Correspondence
//!
//! This module documents the structural correspondence between the executable
//! Tokio runtime (`unverified_rt/`) and the Verus ghost proofs (`framework/`, `sync/`).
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
//! │  VersionedDependencyController  ←→  DepController       │
//! │    .get_prior_dependency_and_update  ←→  register_task  │
//! │    .remove_dependency           ←→  (no ghost op)       │
//! │                                                         │
//! │  spawn_task                     ←→  lifecycle_with_     │
//! │                                     controller          │
//! │    1. await prior Notify        ←→  await_deps_proof    │
//! │    2. execute body              ←→  (business logic)    │
//! │    3. notify_one successors     ←→  notify_successors   │
//! └──────────────────────────────────────────────────────────┘
//!
//! ┌──────────────────────────────────────────────────────────┐
//! │  Ghost Model (Verus)                                    │
//! │                                                         │
//! │  framework/boundary.rs    commit_effects, advance_head  │
//! │  framework/ghost_state.rs DepState, TaskPermit, resolved    │
//! │  framework/refinement.rs  abstraction, determinism thm  │
//! │  sync/pessimistic/        lifecycle_with_controller,     │
//! │                           dep_controller                 │
//! │  sync/tokenized/          CommitSM, TokenizedCommitCtx  │
//! └──────────────────────────────────────────────────────────┘
//! ```
//!
//! # Data Structure Correspondence
//!
//! | Runtime type                        | Ghost type              | Notes                              |
//! |-------------------------------------|-------------------------|-------------------------------------|
//! | `DashMap<(ObjId,SeqNum), TaskEntry>` | `DepController.registered: Map<ObjId,SeqNum>` | Runtime tracks per-slot; ghost tracks per-object high-water mark |
//! | `Arc<Notify>`                       | `TaskPermit` (linear token) | Runtime uses async signaling; ghost uses linear consumption |
//! | task body return                    | `CommitProof`           | Runtime ordering is structural (sequential async); ghost uses linear proof token |
//!
//! # Protocol Invariants
//!
//! 1. **Unique task IDs**: Each `TaskID` must be used exactly once across
//!    all `spawn_task` calls sharing a controller.  In the ghost model,
//!    `commit_effects` requires `!completed_tasks.contains(task_id)`.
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
//!    model, `await_deps_proof` establishes `all_deps_resolved`.
//!
//! 3. **Commit-before-signal ordering**: The task body completes before
//!    `notify_one()` is called. This is structurally guaranteed by sequential
//!    execution within the `async` block. In the ghost model, this is enforced
//!    by `CommitProof` linearity — `notify_successors` consumes the proof
//!    that `commit_and_prove` produced.
//!
//! 4. **Version monotonicity**: `get_prior_dependency_and_update` increments
//!    per-object versions by exactly 1 (`seq_num.next()`), matching
//!    `register_task`'s `registered[obj] + 1` and `advance_head`'s
//!    `head_version(head, obj).next_spec()`.
//!
//! # Trust Boundary
//!
//! The following operations are **verified** (machine-checked by Verus):
//! - `commit_effects` (framework/boundary.rs)
//! - `commit_and_prove` (sync/pessimistic/protocol.rs)
//! - `lemma_commit_preserves_resolved` (framework/boundary.rs)
//! - `lemma_commit_preserves_controller_inv` (sync/pessimistic/dep_controller.rs)
//! - `theorem_deterministic_execution` (framework/refinement.rs)
//!
//! The following operations are **trusted** (modeled with `external_body`):
//! - `register_task` — models DashMap registration
//! - `await_deps_proof` — models async Notify await
//! - `init_controller` — models initial controller state
//!
//! The runtime ↔ ghost correspondence itself is **structural** (this document):
//! - The async block in `spawn_task` follows the same sequencing as
//!   `lifecycle_with_controller`
//! - `remove_dependency` is safe (see dep_controller.rs)
//! - Version arithmetic matches (`next()` ↔ `next_spec()`)
