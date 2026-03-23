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
//! | `signal`  | `TrustedNotify` (one-shot blocking signal)             |
//! | `signal_facts` | Persistent committed-fact context + resolution lemmas |
//! | `vdc`     | `TrustedVdc` (`DashMap`-backed) + proof contract     |
//! | `lifecycle` | internal proof-side worker simulation               |
//! | `pool`    | `TrustedPool`, `PoolHandle` (thread pool)           |
//! | `store`   | `InMemoryStore` sample `CommitStore` implementation  |
//! | `task`    | joinable + detached spawn orchestration            |
//!
//! # Trust surface
//!
//! | Trusted component              | Reason                                |
//! |--------------------------------|---------------------------------------|
//! | `TrustedNotify` blocking       | `std::sync::Mutex` + `Condvar`        |
//! | `TrustedVdc` map operations    | `dashmap::DashMap` (sharded)          |
//! | `TrustedPool` worker loop      | `crossbeam-channel` + `std::thread`   |
//! | `task::invoke_task_body`       | Opaque user closure invocation        |
//! | User-supplied `body` closure   | Orthogonal to ghost protocol          |
//!
//! **`await_one_signal_fact_proof` eliminated.** The former trusted bridge
//! from signal-fact observation to `resolved(...)` is gone.  The lifecycle
//! proof now discharges initial-version dependencies directly from
//! `dep_state.head` and discharges waited dependencies from the persistent
//! committed facts tracked in `SignalFactCtx`, so no trusted jump is needed.
//!
//! The proof-side model for the remaining connections
//! (register → await → execute → signal) reuses the same ghost infrastructure
//! as the pessimistic lifecycle path (`sync/pessimistic/lifecycle.rs`).
//! `spawn_task_verified`, `spawn_task_verified_detached`, and the submitted
//! worker sequencing now verify directly.
//! `TrustedVdc` also exposes a ghost `registered_view` and `allocated_task_ids`
//! interface, a tracked `TrustedVdcState` token, and proof wrappers from that
//! state/view boundary into the existing `register_task` model.
//! The public `spawn_task_verified` path now requires the tracked `TrustedVdcState`,
//! so the weaker non-proof-carrying spawn overload is gone.
//! The raw VDC registration/cleanup helpers are also crate-only now, so the
//! public VDC interface stays aligned with that stateful workflow.
//! The commit-side bridge is justified by the proof-side simulation lemma in
//! `lifecycle.rs`.
//! `signal_facts.rs` keeps the persistent committed-fact state machine and the
//! wrapper API together, so the lifecycle has a single internal signal-fact
//! story instead of separate state-machine and protocol modules. The lifecycle
//! keeps the weaker
//! `initial_obj_versions_resolved` + `obj_versions_at_or_above_initial`
//! shape and derives non-initial dependency resolution from the
//! `SignalFactCtx` committed summary, eliminating the trusted
//! `await_one_signal_fact_proof` bridge without assuming successor deps are
//! pre-resolved before the wait.
mod lifecycle;
pub mod pool;
pub mod signal;
mod signal_facts;
mod state;
pub mod store;
pub mod task;
pub mod vdc;

pub use pool::{PoolHandle, TrustedPool};
pub use signal::TrustedNotify;
pub use state::{ConcurrentRtState, VerifiedRtState};
pub use store::InMemoryStore;
pub use task::{spawn_task_verified, spawn_task_verified_concurrent, spawn_task_verified_detached};
pub use vdc::{TaskSpec, TrustedVdc, TrustedVdcState};
