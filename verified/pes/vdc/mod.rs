//! Versioned dependency controller module for the verified runtime.
//!
//! Each execution run uses one coordinator-owned VDC and its own history and task evidence.
//! The proof scope assumes callers do not mix evidence from separate runs.
//!
//! `Runtime` owns the controller and its state; callers see `VdcState` through `Runtime::state`.
//! The public surface is `VdcState`, `TaskSpec`, `VTaskId`, and the spec helpers that `Runtime`
//! contracts name.
//!
//! - `controller.rs`: construction and task-ID allocation
//! - `cells.rs`: verified task registration
//! - `task_spec.rs`: validated task input
//! - `spec.rs`: task-input and registered-view specifications, and `VdcState` with its transitions
//! - `proof.rs`: lemmas over those specifications
#![deny(unsafe_code)]

mod cells;
mod controller;
mod proof;
mod spec;
mod task_spec;

pub use controller::VTaskId;
pub(crate) use controller::Vdc;
pub use spec::{
    awaits, declared_versions, input_versions, obj_versions_match_registered_view, registered_task,
    registered_version_from_view, spawn_requires, version_after, VdcState, VdcView,
};
pub use task_spec::TaskSpec;

pub(crate) use cells::TaskCells;
pub(crate) use proof::{lemma_declared_versions, lemma_producer};
pub(crate) use spec::task_spec_well_formed;
