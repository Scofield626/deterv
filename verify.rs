//! Verified Deterministic Execution
//!
//! Five parts:
//!   1. Framework (framework/, shared by both runtimes)
//!      - types              — ObjId, SeqNum, TaskId
//!      - store              — trusted runtime store abstraction
//!      - spec::sequential   — Transaction, access counts
//!      - spec::task         — task value semantics and sequential outputs
//!      - spec::history      — sequential transaction histories
//!      - spec::runtime      — DeterministicRuntime, the top-level result
//!      - gsm                — object-version protocol
//!      - permissions / commit
//!                           — per-object concurrent commit API
//!      - proof              — model lemmas and value refinement
//!
//!   2. Pessimistic runtime (verified_rt/)
//!      - signal         — trusted Tokio wakeup for authority cells
//!      - vdc            — Vdc (dependency controller over HashMap with FxBuildHasher)
//!      - pool           — TrustedPool, PoolHandle (worker-local Tokio executors)
//!      - runtime        — Runtime (pool, store, controller, and proof state behind wf)
//!      - task           — registration and the pool-based worker lifecycle
//!      - spec / refinement — authorities, state views, and serial values
//!      - liveness       — Runtime::finish (run completion and serial values)
//!
//!   3. Optimistic runtime (verified_optimistic_rt/)
//!      - run_epoch      — speculate, validate, retry, and commit in input order
//!      - spec / refinement — committed-execution predicates and serial results
//!      - runtime        — Runtime (submitted tasks sealed into epochs by size) and its finish
//!
//!   4. Theorems (theorems.rs)
//!      - both runtimes implement framework::spec::runtime::DeterministicRuntime
//!
//!   5. Distributed protocol (distributed/protocol/, specs and proofs only)
//!      - spec           — the log, object copies and versions, and execution records
//!      - host           — packets, the coordinator and proxy states, and each host operation
//!      - machine        — Cluster (coordinator, proxies, and sent packets) and its invariant
//!      - proof          — the execution records are valid executions of the log
//!      - refinement     — by lemma_task_value_refinement, the results of a log prefix whose
//!                         transactions all have results, and the copies at the versions after
//!                         it, match running it one transaction at a time
//!
//! Files marked `verus::trusted` hold the trusted code.
// Framework
pub mod framework;

// Pessimistic runtime (Verus-world, async dependency waits)
pub mod verified_rt;

// Optimistic runtime (Verus-world, speculative epochs)
pub mod verified_optimistic_rt;

// Top-level theorems over both runtimes
pub mod theorems;

// Distributed protocol (a state machine over framework::spec::task; no exec code)
pub mod distributed {
    pub mod protocol;
}
