//! The Remora protocol's vocabulary: object copies and versions, and the execution records that
//! make a cluster's run valid executions of the log.
//!
//! - spec  — ObjectCopy, Log; version_after, input_versions, respects_access; execution records
//!           (execution, executions) and written copies (is_written_copy, executed_ok)
//! - proof — a version names one written copy; lemma_valid_executions
pub mod proof;
pub mod spec;
