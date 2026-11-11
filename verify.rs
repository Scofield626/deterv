//! Verified Deterministic Execution
//!
//! Six parts:
//!   1. Framework (framework/, shared by both runtimes)
//!      - types              — ObjId, SeqNum, TaskId
//!      - store              — trusted runtime store abstraction; which store holds a version
//!      - spec::sequential   — Transaction, access counts
//!      - spec::task         — task value semantics and sequential outputs
//!      - spec::history      — sequential transaction histories
//!      - spec::runtime      — DeterministicRuntime, the top-level result
//!      - gsm                — object-version protocol
//!      - permissions / commit
//!                           — per-object concurrent commit API
//!      - versioned_dependency — VersionedDependency, the contract for passing one version's
//!                               permit, and relay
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
//!   4. Versioned dependency between the stores of two nodes (distributed/versioned_dependency/)
//!      - link           — trusted channel between nodes
//!      - RemoteSlot     — VersionedDependency of one (object, version) slot over a link
//!
//!   5. Proxy (distributed/proxy/)
//!      - Proxy          — one store instance that runs forwarded transactions with the
//!                         pessimistic worker; inputs arrive through remote slots
//!      - slots          — one cell per (object, version), with its unclaimed capabilities
//!
//!   6. Theorems (theorems.rs)
//!      - both runtimes implement framework::spec::runtime::DeterministicRuntime
//!
//! Files marked `verus::trusted` hold the trusted code.
// Framework
pub mod framework;

// Pessimistic runtime (Verus-world, async dependency waits)
pub mod verified_rt;

// Optimistic runtime (Verus-world, speculative epochs)
pub mod verified_optimistic_rt;

// Versioned dependency between the stores of two nodes, and the proxy
pub mod distributed {
    pub mod proxy;
    pub mod versioned_dependency;
}

// Top-level theorems over both runtimes
pub mod theorems;
