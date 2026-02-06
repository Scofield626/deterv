// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! VerusSync migration track for executable protocol verification.
//!
//! This module is introduced incrementally and kept separate from the existing
//! spec-only proof pipeline so we can land Phase A vertical slices safely.
pub mod harness;
pub mod refines_spec;
pub mod runtime_adapters;
pub mod vdc_exec;
pub mod vdc_sm;
