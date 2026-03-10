// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verified runtime using synchronous primitives for deterministic execution.
//!
//! A Verus-world replacement for the async `unverified_rt/` crate.  Uses
//! a fixed-size thread pool and spin-wait signals (`SyncNotify`)
//! instead of tokio tasks and `Notify`.  Tasks run concurrently across
//! threads; "sync" refers to the use of synchronous primitives (threads +
//! spin-waits) rather than async/await, which is incompatible with vstd.
//! This puts the exec code directly in the Verus world, making the
//! structural correspondence with the ghost lifecycle proofs inspectable
//! by the verifier.
//!
//! # Module layout
//!
//! | Module    | Contents                                              |
//! |-----------|-------------------------------------------------------|
//! | `signal`  | `SyncNotify` (one-shot spin-wait signal)              |
//! | `signal_facts` | Persistent committed-fact context + resolution lemmas |
//! | `vdc`     | `SyncVdc` (versioned dependency controller)           |
//! | `lifecycle` | proof-side local-witness lifecycle + harness       |
//! | `pool`    | `SyncPool`, `PoolHandle` (thread pool)                |
//! | `task`    | stateful `spawn_task_sync` orchestration              |
//!
//! # Trust surface
//!
//! | Trusted component              | Reason                                |
//! |--------------------------------|---------------------------------------|
//! | `SyncNotify` wait hint         | `std::hint::spin_loop` assume_spec    |
//! | `SyncVdc` map operations       | `std::sync::RwLock + HashMap`         |
//! | `SyncPool` worker loop         | `std::sync::mpsc` + `std::thread`     |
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
//! `spawn_task_sync` and the submitted worker sequencing now verify directly.
//! `SyncVdc` also exposes a ghost `registered_view` and `allocated_task_ids`
//! interface, a tracked `SyncVdcState` token, and proof wrappers from that
//! state/view boundary into the existing `register_task` model.
//! The public `spawn_task_sync` path now requires the tracked `SyncVdcState`,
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
pub mod lifecycle;
pub mod pool;
pub mod signal;
mod signal_facts;
pub mod task;
pub mod vdc;

pub use pool::{PoolHandle, SyncPool};
pub use signal::SyncNotify;
pub use task::spawn_task_sync;
pub use vdc::{SyncVdc, SyncVdcState, TaskSpec};
