//! Verified Deterministic Execution
//!
//! Four parts:
//!   1. Framework (framework/, shared by both runtimes)
//!      - types              — ObjId, SeqNum, TaskId
//!      - store              — trusted runtime store abstraction
//!      - spec::sequential   — Transaction, access counts
//!      - spec::task         — task value semantics and sequential outputs
//!      - spec::history      — sequential transaction histories
//!      - spec::liveness     — runs, their environment, and the liveness statement
//!      - spec::runtime      — DeterministicRuntime, the top-level result
//!      - gsm                — object-version protocol
//!      - permissions / commit
//!                           — per-object concurrent commit API
//!      - proof              — model lemmas and value refinement
//!
//!   2. Pessimistic runtime (verified/pes/)
//!      - signal         — trusted Tokio wakeup for authority cells
//!      - vdc            — Vdc (dependency controller over HashMap with FxBuildHasher)
//!      - runtime        — Runtime (pool, store, controller, and proof state behind wf)
//!      - task           — registration and the pool-based worker lifecycle
//!      - spec / refinement — authorities, state views, and serial values
//!      - liveness       — Runtime::finish (run completion and serial values) and its jobs
//!
//!   3. Optimistic runtime (verified/opt/)
//!      - run_epoch      — speculate, validate, retry, and commit in input order
//!      - spec / refinement — committed-execution predicates and serial results
//!      - runtime        — Runtime (submitted tasks sealed into epochs by size) and its finish
//!
//!   4. Theorems (theorems.rs)
//!      - both runtimes implement framework::spec::runtime::DeterministicRuntime
//!
//! Both runtimes use verified/pool.rs for worker-local Tokio executors.
//! Files marked `verus::trusted` hold the trusted code.
pub mod framework;
pub mod verified;
pub mod theorems;
