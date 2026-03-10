// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Versioned dependency controller module for the verified runtime.
//!
//! The public `verified_rt::vdc` surface stays stable, but the implementation
//! is now split by role:
//!
//! - `vdc_exec.rs`: trusted exec shell over `RwLock<HashMap<...>>`
//! - `vdc_model.rs`: pure list/slot modeling for registrations
//! - `vdc_linking.rs`: proof objects and registration-to-permit linkage

mod vdc_exec;
mod vdc_linking;
mod vdc_model;

pub use vdc_exec::*;
pub use vdc_linking::*;
pub use vdc_model::*;
