// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Concurrent runtime using synchronous primitives for deterministic execution.
//!
//! A Verus-world replacement for the async `runtime/` crate.  Uses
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
//! | `committed` | proof-side committed-version token substrate        |
//! | `signal`  | `SyncNotify` (one-shot spin-wait signal)              |
//! | `signal_fact_sm` | `SignalFactSM` tokenized SM (persistent committed facts) |
//! | `signal_protocol` | Wrapper API for `SignalFactSM` + core resolution lemma |
//! | `vdc`     | `SyncVdc` (versioned dependency controller)           |
//! | `lifecycle` | proof-side local-witness lifecycle + harness       |
//! | `pool`    | `SyncPool`, `PoolHandle` (thread pool)                |
//! | `task`    | stateful `spawn_task_sync` + proof-carrying spawn     |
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
//! The proof-side registration API now also bundles per-object wait witnesses
//! and signal obligations, so the lifecycle proof consumes evidence returned by
//! registration rather than reconstructing it separately.
//! The public `spawn_task_sync` path now requires the tracked `SyncVdcState`,
//! so the weaker non-proof-carrying spawn overload is gone.
//! The raw VDC registration/cleanup helpers are also crate-only now, so the
//! public VDC interface stays aligned with that stateful workflow.
//! `spawn_task_sync_with_registration` keeps the bundled registration
//! witness attached to the spawned task handle across the `SyncPool::submit`
//! boundary, and the submitted worker now consumes a slot-bearing registration
//! bundle plus registration-derived wait/signal witness batches on its exec
//! wait/notify path.
//! `SyncNotify` now also carries a non-trivial per-slot signal token in its
//! atomic invariant, together with a proof-side reader for that persistent
//! signal state.
//! The commit-side bridge (worker signaling without exec-thread `CommitProof`)
//! is justified by the proof-side simulation lemma in `lifecycle.rs`.
//! P9 adds a proof-side committed-version token layer in `committed.rs`:
//! `CommitProof` can be reinterpreted as per-object committed tokens and used
//! to discharge successor wait witnesses in proof.
//! P9b adds `SignalFactSM` (`signal_fact_sm.rs`) and the wrapper protocol
//! (`signal_protocol.rs`): a VerusSync tokenized state machine with
//! `persistent_map` committed facts.  The lifecycle keeps the weaker
//! `initial_obj_versions_resolved` + `obj_versions_at_or_above_initial`
//! shape and derives non-initial dependency resolution from the
//! `SignalFactCtx` committed summary, eliminating the trusted
//! `await_one_signal_fact_proof` bridge without assuming successor deps are
//! pre-resolved before the wait.
pub mod committed;
pub mod lifecycle;
pub mod pool;
pub mod signal;
pub mod signal_fact_sm;
pub mod signal_protocol;
pub mod task;
pub mod vdc;

pub use pool::{PoolHandle, SyncPool};
pub use signal::SyncNotify;
pub use task::{spawn_task_sync, spawn_task_sync_with_registration, SpawnedTask};
pub use vdc::{SyncVdc, SyncVdcState};
