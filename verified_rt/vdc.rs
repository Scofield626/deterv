// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Versioned dependency controller module for the verified runtime.
//!
//! The public `verified_rt::vdc` surface is intentionally small:
//! `TrustedVdc`, `TrustedVdcState`, `TaskSpec`, and the spec helpers that appear in
//! the public `spawn_task_verified` contract. The implementation is split by role:
//!
//! - `vdc_exec.rs`: trusted exec shell over `RwLock<HashMap<...>>`
//! - `vdc_model.rs`: pure list/slot modeling for registrations
//! - `vdc_linking.rs`: proof objects and registration-to-permit linkage

mod vdc_exec;
mod vdc_linking;
mod vdc_model;

pub use vdc_exec::{TrustedVdc, TrustedVdcState};
pub use vdc_model::{
    obj_versions_match_registered_view, obj_versions_write_set, registered_version_from_view,
    registered_view_after_verified_rt_registration, TaskSpec,
};

pub(crate) use vdc_exec::VerifiedRtExecHandleBundle;
pub(crate) use vdc_linking::{
    lemma_registered_versions_below_max, obj_versions_match_registered,
    permit_matches_first_occurrence, register_task_model, VerifiedRtRegistrationWitness,
};
pub(crate) use vdc_model::{
    first_occurrence_map, lemma_registered_view_after_written_obj,
    lemma_task_spec_entry_matches_first_occurrence, task_spec_well_formed, unique_obj_ids,
};
