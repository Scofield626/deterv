//! Verified Deterministic Execution
//!
//! Three parts:
//!   1. Framework (framework/, shared by both runtimes)
//!      - types              — ObjId, SeqNum, TaskId
//!      - store              — trusted runtime store abstraction
//!      - spec::versions     — advance_head, head_version
//!      - spec::sequential   — Transaction, ExecutionState
//!      - spec::task         — task value semantics and sequential outputs
//!      - gsm                — object-version protocol
//!      - permissions / commit
//!                           — per-object concurrent commit API
//!      - refinement         — final version equality from counts and completion
//!
//!   2. Pessimistic runtime (verified_rt/)
//!      - signal         — trusted Tokio wakeup for authority cells
//!      - vdc            — Vdc (dependency controller over HashMap with FxBuildHasher)
//!      - pool           — TrustedPool, PoolHandle (worker-local Tokio executors)
//!      - task           — spawn_task (pool-based lifecycle)
//!      - liveness       — finish_run (run completion and serial versions)
//!
//!   3. Optimistic runtime (verified_optimistic_rt/)
//!      - run_epoch      — speculate, validate, retry, and commit in input order
//!      - liveness       — run_epoch_to_completion (epoch completion and serial results)
//!
//! docs/verus-tcb.md lists the trusted code; scripts/verus-line-count.sh counts it.
// Framework
pub mod framework;

// Pessimistic runtime (Verus-world, async dependency waits)
pub mod verified_rt;

// Optimistic runtime (Verus-world, speculative epochs)
pub mod verified_optimistic_rt;
