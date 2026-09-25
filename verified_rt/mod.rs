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
//! | `signal`  | `TrustedNotify` + `GhostOneShot<G>` (one-shot blocking signal / ghost channel) |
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
//! | `GhostOneShot::{send,wait}`    | cross-thread relay of the one `phase` token (Mutex+Condvar happens-before); the **only** handoff-content trust |
//! | `TrustedVdc` map operations    | `dashmap::DashMap` (sharded) — controller cap/cell bookkeeping |
//! | `TrustedPool` worker loop      | `crossbeam-channel` + `std::thread`   |
//! | `store::reject_access`         | Unconditional panic on invalid access |
//! | User-supplied `body` closure   | Orthogonal to ghost protocol          |
//!
//! Workers call `commit_effects_concurrent` after executing the task body,
//! which applies writes to the `CommitStore` (trusted runtime) and advances
//! per-object ghost access permits via `AtomicInvariant`/`GhostVar` (verified).
//! The authority handoff is now **real**: `pre_publish_initial_cells` performs a
//! verified genesis `do_publish`, each worker's `publish_permit` runs the
//! verified `do_publish` + relays the `Ready` phase token through
//! `GhostOneShot`, and `wait_and_take` runs the verified `do_take` withdraw
//! (its permit content proven from `wf_authority_content` — no `assume_new`).
//! `publish_cap` / `take_cap` / `phase` tokens come from the verified
//! `AuthorityProtocol` state machine, which enforces the full
//! `Pending -> Ready(AccessPermit) -> Taken` lifecycle.
//!
//! **Not yet closed:** the terminal-permit *harvest* — populating
//! `ConcurrentRtState::terminal_permits` to exercise
//! `theorem_runtime_refines_sequential` on non-empty data — remains blocked
//! (the terminal `take_cap` is stranded in the trusted controller; surfacing it
//! needs a new trusted extraction, which the soundness gate disallows).  See
//! `docs/option-b-progress.md`.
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
pub use task::{
    harvest_terminal_permit, spawn_task_verified_concurrent,
    spawn_task_verified_concurrent_detached, TaskCompletion, TaskHandle,
};
pub use vdc::{TaskSpec, TrustedVdc, TrustedVdcState, VTaskId};
