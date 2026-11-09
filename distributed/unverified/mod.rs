// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Remora's stateful execution path, ported to deterv's types.
pub mod networking;

/// Default channel size for communication between components.
pub const DEFAULT_CHANNEL_SIZE: usize = 100_000;
