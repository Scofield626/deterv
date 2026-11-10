//! The Remora protocol: a coordinator and proxies exchanging packets.
//! A transaction's results are its serial result once every transaction before it has a result.
//! Once every transaction has a result, every copy at an object's final version holds the
//! object's serial value.
//!
//! - spec       — Transaction, ObjectCopy, Constants; the serial reference serial_outputs,
//!                state_after, version_after, input_versions; respects_access, is_serial_copy
//! - host       — Packet, Coordinator, Proxy; each host operation's guard and effect
//! - machine    — Cluster, one transition per host operation; the invariant conjuncts
//!                coordinator_serial, packets_serial, stores_serial, reads_serial; is_behavior,
//!                reachable
//! - proof      — lemmas about the serial reference
//! - refinement — theorem_results_serial, theorem_final_values_serial,
//!                theorem_deployment_independent; lemma_complete_run_exists satisfies their
//!                hypotheses
pub mod host;
pub mod machine;
pub mod proof;
pub mod refinement;
pub mod spec;
