#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Experimental async runtime with verified permit and commit orchestration.
//!
//! Worker threads host Tokio local executors. Dependency waits suspend futures;
//! task bodies retain the synchronous, access-checked callback API.
//! Factories cross threads instead of futures because Verus currently rejects
//! auto-trait checking for verified async functions (upstream issue #2323).
//!
//! # Module layout
//!
//! | Module    | Contents                                              |
//! |-----------|-------------------------------------------------------|
//! | `authority_cell` | Internal per-slot authority-transfer substrate |
//! | `signal`  | `TrustedNotify` + `GhostOneShot<G>` (legacy blocking signal / async ghost channel) |
//! | `vdc`     | `Vdc` (`DashMap`-backed) + proof contract     |
//! | `pool`    | `TrustedPool`, `PoolHandle` (local executors)           |
//! | `store`   | `InMemoryStore` sample `CommitStore` implementation  |
//! | `versioned_store` | Verified single-version `VersionedStore` implementation |
//! | `state`   | `Authorities` and `TerminalPermits`                  |
//! | `task`    | `spawn_task` orchestration       |
//!
//! # Trust surface
//!
//! | Trusted component              | Reason                                |
//! |--------------------------------|---------------------------------------|
//! | `GhostOneShot::{send,wait}`    | cross-thread relay of the one `phase` token (Tokio notification permit); the **only** handoff-content trust |
//! | `Vdc` map operations    | `dashmap::DashMap` (sharded) — controller cap/cell bookkeeping |
//! | `TrustedPool` worker loop      | Tokio local executors + `std::thread`   |
//! | `store::reject_access`         | Unconditional panic on invalid access |
//! | User-supplied `body` closure   | Orthogonal to ghost protocol          |
//!
//! Workers call `commit_effects` after executing the task body,
//! which applies writes to the `CommitStore` (trusted runtime) and advances
//! per-object ghost permits via `AtomicInvariant`/`GhostVar` (verified).
//! Setup retains initial permissions in the coordinator's tracked state.
//! First registration transfers them directly; each worker's `publish_permit` runs the
//! verified `do_publish` + relays the `Ready` phase token through
//! `GhostOneShot`, and `wait_and_take` runs the verified `do_take` withdraw
//! (its permit content proven from `wf_authority_content` — no `assume_new`).
//! `publish_cap` / `take_cap` / `phase` tokens come from the verified
//! `AuthorityProtocol` state machine, which enforces the full
//! `Pending -> Ready(Permit) -> Taken` lifecycle.
//!
//! `VdcState` records registration history and successful completion tokens.
//! Closing freezes registration; collection obtains terminal object permits. Its `finish`
//! theorem derives version/count and completion correspondence for arbitrary
//! logs. Final store-value equality additionally needs the workload assumptions
//! and semantic induction in `docs/task-semantics.md`.
pub(crate) mod authority_cell;
mod authority_protocol;
pub mod pool;
pub mod signal;
mod state;
pub mod store;
pub mod task;
pub mod vdc;
pub mod versioned_store;

pub use pool::{PoolHandle, TrustedPool};
pub use signal::TrustedNotify;
pub use state::{Authorities, TerminalPermits};
pub use store::InMemoryStore;
pub use task::{
    collect_terminal_permit, spawn_task, spawn_task_detached, TaskCompletion, TaskHandle,
};
pub use vdc::{TaskSpec, VTaskId, Vdc, VdcState};
pub use versioned_store::VersionedStore;
