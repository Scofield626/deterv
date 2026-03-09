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
//! | `await_one_signal_fact_proof`  | Signal-fact to `resolved(...)` bridge |
//! | `SyncVdc` map operations       | `std::sync::RwLock + HashMap`         |
//! | `SyncPool` worker loop         | `std::sync::mpsc` + `std::thread`     |
//! | `task::invoke_task_body`       | Opaque user closure invocation        |
//! | User-supplied `body` closure   | Orthogonal to ghost protocol          |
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
//! wait/notify path. On the proof-carrying wait side, the worker now also
//! materializes a per-slot signal-fact batch from `SyncNotify` before crossing
//! the final trusted dep-state bridge.
//! The proof-side lifecycle now uses that same signal-fact batch bridge shape,
//! rather than depending directly on the older per-witness bridge.
//! `SyncNotify` now also carries a non-trivial per-slot signal token in its
//! atomic invariant, together with a proof-side reader for that persistent
//! signal state.
//! The remaining hard gap is still the final commit-side bridge:
//! successful signaling in the worker does not consume an exec-thread
//! `CommitProof`, but that path is now justified by the proof-side simulation
//! lemma in `lifecycle.rs`.
//! P9 now adds a proof-side committed-version token layer in `committed.rs`:
//! `CommitProof` can be reinterpreted as per-object committed tokens and used
//! to discharge successor wait witnesses in proof. The remaining work is to
//! wire those tokens through the exec `SyncNotify` path.
pub mod committed;
pub mod lifecycle;
pub mod pool;
pub mod signal;
pub mod task;
pub mod vdc;

pub use pool::{PoolHandle, SyncPool};
pub use signal::SyncNotify;
pub use task::{spawn_task_sync, spawn_task_sync_with_registration, SpawnedTask};
pub use vdc::{SyncVdc, SyncVdcState};
