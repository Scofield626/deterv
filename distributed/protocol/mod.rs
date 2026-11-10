//! The Remora protocol's serial reference: what each object holds, at which version, after each
//! prefix of the log.
//!
//! - spec  — Transaction, ObjectCopy, Constants; the serial reference serial_outputs,
//!           state_after, version_after, input_versions; respects_access, is_serial_copy
//! - proof — lemmas about the serial reference
pub mod proof;
pub mod spec;
