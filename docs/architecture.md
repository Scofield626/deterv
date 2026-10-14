# Repository organization

DeterV has separate Cargo and Verus build entry points.
`lib.rs` exposes the unverified Tokio runtime to Cargo.
`verify.rs` verifies the shared framework, async dependency runtime, and optimistic runtime with Verus.
It also verifies the initial BlockSTM per-key read component in `verified_block_stm/`.
Test and benchmark binaries include those same source modules; they do not contain another implementation of the runtime.

## Code ownership

| Location | Responsibility |
|---|---|
| `framework/types.rs` | Object, version, task, and authority-identity types |
| `framework/spec/versions.rs` | Current object version and version advancement |
| `framework/spec/sequential.rs` | Reference-log accesses, sequential execution, and local model lemmas |
| `framework/gsm.rs` | Object-version protocol, global committed-version projection, and transition proofs |
| `framework/permissions.rs` | Exclusive `Permit` ownership and per-object invariants |
| `framework/commit.rs` | Apply writes, advance permits, and bind application evidence |
| `framework/store.rs` | Store interface, checked task facade, and local application witness |
| `framework/refinement.rs` | Derive sequential-state equality from counts and completion |
| `verified_rt/state.rs` | Shared authority handles, separate terminal permits, and the final refinement proof |
| `verified_rt/task.rs` | Register, execute, publish, and construct completion evidence |
| `verified_rt/vdc/controller.rs` | Registration history, lifecycle, and trusted concrete map operations |
| `verified_rt/vdc/registration.rs` | Task input validation, dependency-slot specifications, and local lemmas |
| `verified_rt/authority_protocol.rs`, `authority_cell.rs` | One-shot transfer of exact permits |
| `verified_rt/pool.rs`, `signal.rs`, `store.rs` | Worker completion contracts, async signals, and shared store state |
| `verified_optimistic_rt/mod.rs` | Validate reads, commit in input order, and retain execution and write witnesses |
| `verified_optimistic_rt/speculation.rs` | Speculate, track reads, and preserve verified callback outputs |
| `verified_optimistic_rt/phase.rs` | Require worker joins before commits and record the committed prefix observed during speculation |
| `verified_block_stm/reads.rs` | Select the nearest earlier writer and return its value and origin, or an estimate dependency |
| `verified_block_stm/captured_reads.rs` | Retain each first value and origin, including absence, for one reader |
| `verified_block_stm/write_batch.rs` | Fold duplicate writes, identify obsolete keys, and detect newly written keys |
| `verified_block_stm/versions.rs` | Replace, mark, and remove one writer entry under exclusive access |
| `verified_block_stm/ordered_reads.rs` | Trusted standard-library range contracts missing from the pinned vstd |
| `unverified_rt/` | Separate asynchronous implementation, outside the checked theorem |
| `shared/fxhash.rs` | One ordinary Rust hasher source shared by the runtimes |
| `shared/worker_pool.rs` | Fixed worker threads, input queue, local executors, and shutdown shared by both pool adapters |

The [design book](design.md) explains the access-permit mechanism and store API.
See the [task contract](task-semantics.md) for assumptions about shared store state and the [trust inventory](verus-tcb.md) for the scope of verification.
The [refinement implementation plan](refinement-plan.md) records the GSM design, implementation stages, and acceptance criteria.

`framework/spec/` defines the sequential reference model and keeps its local lemmas nearby.
`framework/refinement.rs` proves final version and task-completion equality against that model.
Permission ownership and executable commits remain separate modules.
Runtime proofs stay with the components whose ownership rules they enforce.

The BlockSTM read component borrows one immutable per-key map and an already captured initial value.
Its contract covers strict predecessor selection, estimates, initial absence, and the exact supplying incarnation and value.
Per-key updates preserve unrelated entries; replacement requires a higher incarnation and clears the estimate flag.
These updates require exclusive map access and do not verify the imported relaxed atomic flag.
Captured reads retain shared value handles across map changes; unresolved dependencies leave the cache unchanged.
The cache caller must supply the correct key's protected map and initial value.
Callback invocation evidence and block/incarnation ownership are not established by the cache.
Write-batch preparation borrows final values and preserves the original vector for the framework's ordered commit boundary.
Its key set matches `framework::store::write_data_objs`; it does not publish shared entries or advance the validated prefix.
It is not yet connected to the imported Aptos map or scheduler.
Shared-map synchronization, block-start capture, publication, and validation remain unverified.
Composition will reuse the existing framework's commit boundary, application witnesses, and version/completion theorem.

This layout separates responsibilities; it does not classify whole directories as trusted or verified.
For example, `framework/store.rs` contains both trusted storage operations and verified access checks.
The trust inventory identifies the assumptions used by verified callers.

## Tests and benchmarks

| Location | Purpose | Command |
|---|---|---|
| `tests/*.rs` | Tokio implementation tests | `cargo test` |
| `tests/verified_runtime/suite.rs`, `smoke.rs` | Verified runtime entry point and dependency-runtime tests | `scripts/verus-test.sh` |
| `tests/verified_runtime/optimistic.rs` | Validation, retries, ordered commits, and epoch completion | Included in the smoke suite |
| `tests/verified_runtime/refinement.rs` | Verified two-object refinement integration test, including a task with no accesses | Included in the smoke suite |
| `tests/verus/` | Valid controls and intentionally rejected callers | `scripts/verus-negative-tests.sh` |
| `scripts/verus-mutation-tests.sh` | Reject invalid application evidence, read tracking, retries, and completion | Included in `scripts/verus-test.sh` |
| `benches/throughput.rs` | Joinable verified-runtime throughput run | `scripts/verus-bench.sh` |
| `benches/compare.rs` | Offered-load comparison of both actual runtimes | `scripts/verus-compare.sh` |
| `benches/support/workload.rs`, `runner.rs` | Shared workload generation, timing, and benchmark scheduling | Used by the benchmark entry points |
| `tests/support/runtime.rs` | Shared synchronous setup and submission helpers | Included by tests and benchmarks |

Harness setup and benchmark scheduling are outside checked caller reasoning.
The refinement example verifies its actual calls.
Keeping harnesses outside `verified_rt/` makes this distinction visible and avoids including timing and workload code in core verification.

Benchmark task bodies perform calibrated work and return no store updates; the comparison does not measure access-check scanning overhead.
Both spawn paths maintain registration history, but benchmark scheduling does not verify its callers or establish the completion and harvest premises of `VdcState::finish`.

The scripts build dependencies under `target/verus-deps/` and executable artifacts under `target/verus-bin/`.
The `suite.rs` test entry is deliberately not named `main.rs`: Cargo auto-discovers a test directory containing `main.rs`, while this suite requires the Verus toolchain.
Cargo benchmark discovery is disabled because the benchmark entry points also require Verus.
Use the benchmark scripts listed above to build and run them.

## Cleanup decisions

The organization audit removed the following duplication:

- Cargo synchronous runtime mirrors, which tested different map/channel implementations.
  Pool and signal edge cases now exercise the actual runtime.
- A second hasher and a second benchmark workload generator.
- The uncalled abstract execution-trace and batch-refinement proof branches.
  The controller's count-based proof and the store-application mutation checks remain the active proof path.
- The redundant `DepState` projection and theorem wrappers around final version equality.
  The runtime now constructs `ExecutionState` directly and uses one count-and-completion lemma.
- The unused version-determinism corollary, sequential prefix-step lemma, task-membership accessor, and sequence comparison helpers.
- The documentation-only Rust correspondence module.
  Its current scope is described in [unverified runtime notes](unverified-runtime.md).

The runtime directories remain separate because their scheduling and build models differ.
`task.rs` retains the worker and completion constructor together so its private completion-token boundary remains auditable; splitting it merely by line count would spread that boundary across modules.
The authority protocol and concrete cell remain separate because their proof and substrate roles differ.

Superseded implementation plans and progress records are preserved under `docs/archive/`.
The core design book remains at [docs/design.md](design.md).
`docs/ref/` holds external proof-writing references; the [documentation index](README.md) lists current guides.
