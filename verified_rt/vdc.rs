// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Versioned dependency controller module for the verified runtime.
//!
//! The public `verified_rt::vdc` surface is intentionally small:
//! `TrustedVdc`, `TrustedVdcState`, `TaskSpec`, and the spec helpers that appear in
//! the public `spawn_task_verified_concurrent` contract.
//!
//! - `vdc_exec.rs`: trusted exec shell over `DashMap`
//! - `vdc_model.rs`: pure list/slot modeling for registrations

mod vdc_exec;
mod vdc_model;

pub use vdc_exec::pending_take_caps_match_registered;
pub use vdc_exec::{TrustedVdc, TrustedVdcState};
pub use vdc_model::{
    obj_versions_match_registered_view, obj_versions_write_set, registered_version_from_view,
    registered_view_after_verified_rt_registration, TaskSpec,
};

pub(crate) use vdc_exec::{
    lemma_publish_cap_for_slot_fields, lemma_publish_cap_seq_for_slots_entry,
    lemma_publish_cap_seq_for_slots_len, lemma_take_cap_for_slot_fields,
    lemma_take_cap_seq_for_slots_entry, lemma_take_cap_seq_for_slots_len,
    publish_cap_seq_for_slots, take_cap_seq_for_slots, VerifiedRtExecHandleBundle,
};
pub(crate) use vdc_model::{
    lemma_next_slot_seq_entry, lemma_next_slot_seq_len, lemma_prior_slot_seq_entry_obj,
    lemma_registered_match_entry_at_or_after_initial,
    lemma_registered_view_after_verified_rt_registration_fn, next_slot_seq, prior_slot_seq,
    registered_view_after_verified_rt_registration_fn, task_spec_well_formed, unique_obj_ids,
};
