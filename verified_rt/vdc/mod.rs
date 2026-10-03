// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Versioned dependency controller module for the verified runtime.
//!
//! The public `verified_rt::vdc` surface is intentionally small:
//! `TrustedVdc`, `TrustedVdcState`, `TaskSpec`, and the spec helpers that
//! appear in the public `spawn_task_verified_concurrent` contract.
//!
//! - `controller.rs`: controller state, checked lifecycle, and trusted map operations
//! - `registration.rs`: pure list/slot modeling for registrations

mod controller;
mod registration;

pub use controller::{TrustedVdc, TrustedVdcState, VTaskId};
pub use registration::{
    obj_versions_access_set, obj_versions_match_registered_view, registered_version_from_view,
    registered_view_after_verified_rt_registration, TaskSpec,
};

pub(crate) use controller::VerifiedRtExecHandleBundle;
pub(crate) use registration::{
    first_seq_for_obj, lemma_next_slot_seq_entry, lemma_next_slot_seq_len,
    lemma_prior_slot_seq_entry_obj, lemma_registered_match_entry_at_or_after_initial,
    lemma_registered_view_after_verified_rt_registration_fn, next_slot_seq, prior_slot_seq,
    registered_view_after_verified_rt_registration_fn, task_spec_well_formed, unique_obj_ids,
};
