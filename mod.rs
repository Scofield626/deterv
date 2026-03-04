// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verified Deterministic Execution Framework
//!
//! Two-layer architecture:
//!   1. Framework (root level, reusable, mechanism-agnostic)
//!      - types          — ObjId, SeqNum, TaskId
//!      - ghost_state    — DepState, Permit, resolved
//!      - boundary       — commit_effects contract + monotonicity
//!      - sequential_model — Transaction, ExecutionState
//!      - refinement     — Abstraction (direct projection), lifting, determinism theorem
//!
//!   2. Concrete implementations (sync/)
//!      - tracked/       — plain tracked ghost structs
//!      - tokenized/     — tokenized_state_machine (CommitSM)
//!      - pessimistic/   — Permit construction, lifecycle, runtime adapters, harness
// Framework modules
pub mod boundary;
pub mod ghost_state;
pub mod refinement;
pub mod sequential_model;
pub mod types;

// Concrete implementations
pub mod sync;
