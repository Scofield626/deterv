//! Cargo entry point for the unverified DeterV runtimes.
//! Use [`unverified::pes`] for declared accesses, [`unverified::opt`] for
//! speculative epochs, and [`unverified::block_stm`] for typed blocks.
#![deny(unsafe_code)]

pub mod distributed;
pub mod unverified;
