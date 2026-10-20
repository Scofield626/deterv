#![deny(unsafe_code)]
//! Versioned dependency controller module for the verified runtime.
//!
//! Each execution run uses one coordinator-owned VDC and its own history and task evidence.
//! The proof scope assumes callers do not mix evidence from separate runs.
//!
//! The public `verified_rt::vdc` surface is intentionally small:
//! `Vdc`, `VdcState`, `TaskSpec`, and the spec helpers that
//! appear in the public `spawn_task` contract.
//!
//! - `controller.rs`: construction and task-ID allocation
//! - `history.rs`: verified registration, completion history, and closure
//! - `cells.rs`: verified handoff registration and terminal claims
//! - `registration.rs`: pure list/slot modeling for registrations

mod cells;
mod controller;
mod history;
mod registration;

pub use controller::{VTaskId, Vdc};
pub use history::VdcState;
pub use registration::{
    first_occurrence_map, obj_versions_access_set, obj_versions_match_registered_view,
    registered_version_from_view, registered_view_after_verified_rt_registration, TaskSpec,
};

pub(crate) use cells::VerifiedRtExecHandleBundle;
pub(crate) use registration::{
    first_seq_for_obj, lemma_first_occurrence_entry, lemma_next_slot_seq_entry,
    lemma_next_slot_seq_len, lemma_prior_slot_seq_entry_obj,
    lemma_registered_match_entry_at_or_after_initial,
    lemma_registered_view_after_verified_rt_registration_fn, next_slot_seq, prior_slot_seq,
    registered_view_after_verified_rt_registration_fn, task_spec_well_formed, unique_obj_ids,
};
