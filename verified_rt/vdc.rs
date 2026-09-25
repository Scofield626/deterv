// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Versioned dependency controller module for the verified runtime.
//!
//! The public `verified_rt::vdc` surface is intentionally small:
//! `TrustedVdc`, `TrustedVdcState`, `TaskSpec`, and the spec helpers that
//! appear in the public `spawn_task_verified_concurrent` contract.
//!
//! - `vdc_exec.rs`: trusted exec shell over `DashMap` with SM token distribution
//! - `vdc_model.rs`: pure list/slot modeling for registrations

mod vdc_exec;
mod vdc_model;

pub use vdc_exec::{TrustedVdc, TrustedVdcState, VTaskId};
pub use vdc_model::{
    obj_versions_access_set, obj_versions_match_registered_view, registered_version_from_view,
    registered_view_after_verified_rt_registration, TaskSpec,
};

pub(crate) use vdc_exec::VerifiedRtExecHandleBundle;
pub(crate) use vdc_model::{
    first_seq_for_obj, lemma_next_slot_seq_entry, lemma_next_slot_seq_len,
    lemma_prior_slot_seq_entry_obj, lemma_registered_match_entry_at_or_after_initial,
    lemma_registered_view_after_verified_rt_registration_fn, next_slot_seq, prior_slot_seq,
    registered_view_after_verified_rt_registration_fn, task_spec_well_formed, unique_obj_ids,
};
