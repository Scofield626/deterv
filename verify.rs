//! Verified Deterministic Execution
//!
//! Three parts:
//!   1. Framework (framework/, shared by both runtimes)
//!      - types              — ObjId, SeqNum, TaskId
//!      - store              — trusted runtime store abstraction
//!      - spec::versions     — advance_head, head_version
//!      - spec::sequential   — Transaction, ExecutionState
//!      - spec::task         — task value semantics and sequential outputs
//!      - spec::history      — sequential transaction histories
//!      - gsm                — object-version protocol
//!      - permissions / commit
//!                           — per-object concurrent commit API
//!      - proof              — model lemmas and version/value refinement
//!
//!   2. Pessimistic runtime (verified_rt/)
//!      - signal         — trusted Tokio wakeup for authority cells
//!      - vdc            — Vdc (dependency controller over HashMap with FxBuildHasher)
//!      - pool           — TrustedPool, PoolHandle (worker-local Tokio executors)
//!      - runtime        — Runtime (pool, store, controller, and proof state behind wf)
//!      - task           — registration and the pool-based worker lifecycle
//!      - spec / refinement — terminal-permit views, final versions, and serial values
//!      - liveness       — Runtime::finish (run completion, serial versions and values)
//!
//!   3. Optimistic runtime (verified_optimistic_rt/)
//!      - run_epoch      — speculate, validate, retry, and commit in input order
//!      - spec / refinement — committed-execution predicates and serial results
//!      - liveness       — run_epoch_to_completion (epoch completion and serial results)
//!
//! docs/verus-tcb.md lists the trusted code; scripts/verus-line-count.sh counts it.
// Framework
pub mod framework;

// Pessimistic runtime (Verus-world, async dependency waits)
pub mod verified_rt;

// Optimistic runtime (Verus-world, speculative epochs)
pub mod verified_optimistic_rt;
