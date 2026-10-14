//! BlockSTM proof components. The imported runtime is not yet verified.
//! Commit and completion proofs will reuse `framework`.
#![deny(unsafe_code)]

mod ordered_reads;
pub(crate) mod reads;
