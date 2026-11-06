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
//! - `history.rs`: verified registration and closure steps that update `VdcState`
//! - `cells.rs`: verified handoff registration and terminal claims
//! - `task_spec.rs`: validated task input
//! - `spec.rs`: task-input, dependency-slot, and registered-view specifications, and `VdcState` with its transitions
//! - `proof.rs`: lemmas over those specifications
#![deny(unsafe_code)]

mod cells;
mod controller;
mod history;
mod proof;
mod spec;
mod task_spec;

pub use controller::VTaskId;
pub(crate) use controller::Vdc;
pub use spec::{
    first_occurrence_map, input_versions, obj_versions_access_set,
    obj_versions_match_registered_view, registered_task, registered_version_from_view,
    registered_view_after_verified_rt_registration, version_after, VdcState, VdcView,
};
pub use task_spec::TaskSpec;

pub(crate) use cells::VerifiedRtExecHandleBundle;
pub(crate) use proof::{
    lemma_first_occurrence_entry, lemma_next_slot_seq_entry, lemma_next_slot_seq_len,
    lemma_prior_slot_seq_entry_obj, lemma_registered_match_entry_at_or_after_initial,
    lemma_registered_view_after_verified_rt_registration_fn, lemma_version_step,
};
pub(crate) use spec::{
    first_seq_for_obj, next_slot_seq, prior_slot_seq,
    registered_view_after_verified_rt_registration_fn, task_spec_well_formed, unique_obj_ids,
};
