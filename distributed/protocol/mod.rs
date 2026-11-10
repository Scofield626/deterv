//! The Remora protocol: a coordinator and proxies exchanging packets.
//! Once the first `n` transactions have results, those results, and every copy at an object's
//! version after them, are those of running the `n` transactions one at a time.
//!
//! - spec       — ObjectCopy, Log; version_after, input_versions, respects_access; execution
//!                records (execution, executions) and written copies (is_written_copy,
//!                executed_ok)
//! - host       — Packet, Coordinator, Proxy; each host operation's guard and effect
//! - machine    — Cluster, one transition per host operation; the invariant conjuncts
//!                coordinator_serial, packets_ok, txns_serial, stores_ok, executed_ok;
//!                is_behavior, reachable
//! - proof      — a version names one written copy; lemma_valid_executions
//! - refinement — theorem_results_serial, theorem_values_serial,
//!                theorem_deployment_independent, by the framework's
//!                lemma_task_value_refinement
pub mod host;
pub mod machine;
pub mod proof;
pub mod refinement;
pub mod spec;
