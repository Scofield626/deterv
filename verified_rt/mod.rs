//! Experimental async runtime with verified permit and commit orchestration.
//!
//! Worker threads host Tokio local executors. Dependency waits suspend futures;
//! workers invoke tasks synchronously through the access-checked `TaskStore` view.
//! Factories cross threads instead of futures because Verus currently rejects
//! auto-trait checking for verified async functions (upstream issue #2323).
//!
//! # Module layout
//!
//! | Module    | Contents                                              |
//! |-----------|-------------------------------------------------------|
//! | `authority_cell` | Internal per-slot authority-transfer substrate |
//! | `signal`  | `TrustedNotify` + `Wakeup` (legacy blocking signal / Tokio wakeup for authority cells) |
//! | `vdc`     | `Vdc` (`HashMap`-backed) + proof contract     |
//! | `pool`    | `TrustedPool`, `PoolHandle` (local executors)           |
//! | `store`   | `InMemoryStore` sample `CommitStore` implementation  |
//! | `spec`   | `Authorities`, their controller agreement, `TerminalPermits`, and refinement views |
//! | `refinement` | `VdcState::finish` connects completion to sequential versions; `lemma_serial_values` connects committed writes to sequential values |
//! | `runtime` | `Runtime`: one handle for the pool, store, controller, proof state, and task handles |
//! | `task`    | Registration and the worker lifecycle behind `Runtime::spawn` |
//! | `liveness` | `Runtime::finish` composes joins, terminal collection, completion, and serial values |
//!
//! # Trust surface
//!
//! | Trusted component              | Reason                                |
//! |--------------------------------|---------------------------------------|
//! | `Wakeup::{new,signal,wait}`, `Receipt` | Tokio notification; `new` binds the wakeup to its cell's instance; `signal` returns evidence for receipts, never authority; `wait` returns the `published` token (A2) |
//! | `lost_wakeup`                  | Panics if a wake arrives without publication; proving this panic cannot occur uses A2; the real bit guards permit withdrawal |
//! | `Vdc` map operations    | `HashMap` with `FxBuildHasher` and the assumed `ObjId` key model |
//! | `TrustedPool`, `PoolHandle`, `LocalFuture`, `block_on` | Tokio local executors + `std::thread` |
//! | `InMemoryStore`                | Sample `CommitStore` implementation   |
//! | User `Task` impls              | `Task::run`'s postcondition is checked for verified tasks and assumed for unverified ones (`framework/spec/task.rs`) |
//!
//! `framework/store.rs` holds the trusted store operations, including `StoreWitness` and `reject_access`.
//!
//! Workers call `commit_effects` after executing the task body,
//! which applies writes to the `CommitStore` (trusted runtime) and advances
//! per-object ghost permits via `AtomicInvariant`/`GhostVar` (verified).
//! Setup retains initial permissions in the coordinator's tracked state.
//! First registration transfers them directly; each worker's `publish_permit` runs the
//! verified `do_publish` in the atomic store that sets the cell's ready bit, and
//! `wait_and_take` runs the verified `do_take` in the atomic swap that clears it
//! (its permit content proven from `wf_authority_content`, not from the wakeup).
//! `publish_cap` / `take_cap` tokens come from the verified `AuthorityProtocol`
//! state machine, which enforces the full `Pending -> Ready(Permit) -> Taken`
//! lifecycle; the cell's atomic invariant holds the `phase` token.
//! Publication returns a receipt, and `TaskCompletion` carries one receipt per
//! successor cell.
//!
//! `VdcState` records registration history, each created cell's identity, and the
//! receipts of joined tasks. Closing freezes registration; collection takes each
//! terminal permit with its recorded receipt, without waiting. Its `finish`
//! theorem derives version/count and completion correspondence for arbitrary
//! logs. Each joined task also delivers its worker's proof that its writes reached
//! the store at its successor versions; `lemma_serial_values` turns these proofs into
//! sequential results and stored values in log order.
//!
//! # Liveness
//!
//! Consider a coordinator that joins each task after its producers. Assume that the pool
//! runs every job and delivers its result, that no job panics, that each wait completes
//! after its signal, that task bodies and storage return, and that the coordinator never
//! runs on a pool worker. Then every registered task completes and every coordinator call
//! returns. Verus checks publication receipts, the ticketed wait, submission evidence, and
//! producer-first joins. `Runtime::finish` composes them with `VdcState::finish` for
//! arbitrary finite registered runs; its returning output certifies task completion,
//! serial object versions, and serial results and stored values. Eventual return itself is
//! a written argument, not a Verus proof.
#![verifier::deprecated_postcondition_mut_ref_style(true)]
pub(crate) mod authority_cell;
pub(crate) mod authority_protocol;
mod liveness;
pub mod pool;
mod refinement;
mod runtime;
pub mod signal;
mod spec;
pub mod store;
pub mod task;
pub mod vdc;

pub use liveness::frontier;
pub use pool::{PoolHandle, TrustedPool};
pub use runtime::Runtime;
pub use signal::TrustedNotify;
pub use spec::TerminalPermits;
pub use store::InMemoryStore;
pub use task::{TaskCompletion, TaskHandle};
pub use vdc::{TaskSpec, VTaskId, VdcState};
