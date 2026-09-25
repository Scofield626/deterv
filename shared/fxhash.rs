// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Minimal FxHash-style hasher for integer keys.
//!
//! DashMap's default `RandomState` (SipHash-1-3) is overkill for the VDC's
//! `(u64, u64)` slot keys and shows up on the serial dispatch critical path.
//! This is the same fast multiply-rotate hash the `rustc-hash` crate uses
//! (and the one the tokio-boc prototype used via `FxHashMap`), inlined here so
//! we don't add an external crate that the Verus build would have to `--extern`.
//!
//! Pure runtime substrate: this module carries no proof obligations and is
//! marked `#[verifier::external]` at its declaration site so Verus ignores it.
use core::hash::{BuildHasher, Hasher};

const SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

/// FxHash state: one accumulator, multiply-rotate mixed.
#[derive(Default, Clone)]
pub struct FxHasher {
    hash: u64,
}

impl FxHasher {
    #[inline]
    fn add(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(SEED);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add(i);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add(i as u64);
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add(i as u64);
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add(i as u64);
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        // General fallback: fold 8 bytes at a time, remainder byte-wise.
        let mut chunks = bytes.chunks_exact(8);
        for c in &mut chunks {
            self.add(u64::from_le_bytes(c.try_into().unwrap()));
        }
        for &b in chunks.remainder() {
            self.add(b as u64);
        }
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

/// `BuildHasher` producing [`FxHasher`]. Drop-in for `DashMap::with_hasher`.
#[derive(Default, Clone)]
pub struct FxBuildHasher;

impl BuildHasher for FxBuildHasher {
    type Hasher = FxHasher;
    #[inline]
    fn build_hasher(&self) -> FxHasher {
        FxHasher::default()
    }
}
