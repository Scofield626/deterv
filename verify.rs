//! Verified Deterministic Execution
//!
//! Two-layer architecture:
//!   1. Framework (framework/, reusable, mechanism-agnostic)
//!      - types              — ObjId, SeqNum, TaskId
//!      - store              — trusted runtime store abstraction
//!      - spec::versions     — advance_head, head_version
//!      - permissions / commit
//!                           — per-object concurrent commit API
//!      - spec::sequential   — Transaction, ExecutionState
//!      - refinement         — abstraction, determinism theorem
//!
//!   2. Verified runtime (verified_rt/)
//!      - signal         — GhostOneShot (Tokio notification and tracked-token relay)
//!      - vdc            — Vdc (DashMap sharded dependency controller)
//!      - pool           — TrustedPool, PoolHandle (worker-local Tokio executors)
//!      - task           — spawn_task (pool-based lifecycle)
// Framework
pub mod framework;

// Verified runtime (Verus-world, async dependency waits)
pub mod verified_rt;

pub mod verified_optimistic_rt;

pub mod verified_block_stm;
