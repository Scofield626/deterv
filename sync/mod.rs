// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Concrete implementations of the verification framework.
//!
//! - `concurrent/`  — per-object concurrent commit worker path
//! - `tracked/`     — plain tracked ghost struct implementation
//! - `tokenized/`   — tokenized_state_machine (CommitSM) implementation
//! - `pessimistic/` — pessimistic scheduling: lifecycle, runtime, harness
pub mod concurrent;
pub mod pessimistic;
pub mod tokenized;
pub mod tracked;
