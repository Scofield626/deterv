//! BlockSTM proof components. The imported runtime is not yet verified.
#![deny(unsafe_code)]

mod ordered_reads;
pub(crate) mod reads;
pub(crate) mod versions;
