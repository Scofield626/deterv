// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verified runtime using synchronous primitives for deterministic execution.
//!
//! A Verus-world replacement for the async `unverified_rt/` crate.  Uses
//! a fixed-size thread pool and blocking one-shot signals (`TrustedNotify`)
//! instead of tokio tasks and `Notify`.  Tasks run concurrently across
//! threads; "sync" refers to the use of synchronous primitives (threads +
//! Mutex/Condvar blocking) rather than async/await, which is incompatible with vstd.
//! This puts the exec code directly in the Verus world, making the
//! structural correspondence with the ghost lifecycle proofs inspectable
//! by the verifier.
//!
//! # Module layout
//!
//! | Module    | Contents                                              |
//! |-----------|-------------------------------------------------------|
//! | `authority_cell` | Internal per-slot authority-transfer substrate |
//! | `signal`  | `TrustedNotify` (one-shot blocking signal)             |
//! | `vdc`     | `TrustedVdc` (`DashMap`-backed) + proof contract     |
//! | `pool`    | `TrustedPool`, `PoolHandle` (thread pool)           |
//! | `store`   | `InMemoryStore` sample `CommitStore` implementation  |
//! | `state`   | `ConcurrentRtState` (per-object invariants)                  |
//! | `task`    | `spawn_task_verified_concurrent` orchestration       |
//! | `direct`  | Direct smoke/bench harnesses over the verified impl  |
//!
//! # Trust surface
//!
//! | Trusted component              | Reason                                |
//! |--------------------------------|---------------------------------------|
//! | `TrustedNotify` blocking       | `std::sync::Mutex` + `Condvar`        |
//! | `TrustedVdc` map operations    | `dashmap::DashMap` (sharded)          |
//! | `TrustedPool` worker loop      | `crossbeam-channel` + `std::thread`   |
//! | `task::invoke_task_body`       | Opaque user closure invocation        |
//! | `authority_cell` slot shell    | Trusted per-slot permit transport     |
//! | User-supplied `body` closure   | Orthogonal to ghost protocol          |
//!
//! Workers call `commit_effects_concurrent` after executing the task body,
//! which applies writes to the `CommitStore` (trusted runtime) and advances
//! per-object ghost write permits via `AtomicInvariant`/`GhostVar` (verified).
//! Initial-version write permits are pre-published into `AuthorityCell`s at
//! init time via `pre_publish_initial_cells`; all acquisition paths go through
//! `wait_and_take`.  Non-initial permits are received through the trusted
//! `AuthorityCell` slot shell after predecessor waits. `PublishCap` /
//! `TakeCap` one-shot tokens come from the verified `AuthorityProtocol`
//! state machine, which enforces the full
//! `Pending -> Ready(WritePermit) -> Taken` lifecycle.
mod authority_cell;
mod authority_protocol;
pub mod direct;
pub mod pool;
pub mod signal;
mod state;
pub mod store;
pub mod task;
pub mod vdc;

pub use pool::{PoolHandle, TrustedPool};
pub use signal::TrustedNotify;
pub use state::{theorem_runtime_refines_sequential, ConcurrentRtState};
pub use store::InMemoryStore;
pub use task::spawn_task_verified_concurrent;
pub use vdc::{TaskSpec, TrustedVdc, TrustedVdcState, VTaskId};
