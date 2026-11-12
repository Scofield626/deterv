# Repository organization

DeterV has separate Cargo and Verus build entry points.
`lib.rs` exposes the unverified Tokio runtime to Cargo.
`verify.rs` verifies the shared framework, async dependency runtime, optimistic runtime, versioned dependency between stores, the proxy, and the top-level theorems with Verus.
Test and benchmark binaries include those same source modules; they do not contain another implementation of the runtime.

## Code ownership

| Location | Responsibility |
|---|---|
| `framework/types.rs` | Object, version, task, and authority-identity types |
| `framework/spec/sequential.rs` | Reference-log accesses and per-object access counts |
| `framework/spec/task.rs` | The `Task` and `TaskView` traits, ordered write application, task value contracts, and sequential outputs |
| `framework/spec/history.rs` | Transactions, length-indexed replay, and sequential histories |
| `framework/spec/runtime.rs` | `DeterministicRuntime`, the top-level result: finishing gives sequential results and stored values |
| `theorems.rs` | The two theorems that name each runtime's `DeterministicRuntime` implementation |
| `framework/proof/sequential.rs` | Lemmas about access counts and predecessor accesses |
| `framework/proof/task.rs` | Conditional value refinement from execution contracts and read agreement, and lemmas on written and stored values |
| `framework/proof/history.rs` | The append lemma and the bridge from `replay` to `values_after` |
| `framework/gsm.rs` | Object-version protocol |
| `framework/permissions.rs` | Exclusive `Permit` ownership and per-object invariants |
| `framework/versioned_dependency.rs` | `VersionedDependency`, the contract for passing one version's permit from one store to another, and `relay` |
| `framework/commit.rs` | Apply writes, advance permits, and bind application evidence |
| `framework/store.rs` | Store interfaces, `ReadWrite` and `Optimistic` handle modes, which store holds a version, the access-checked `TaskStore` view, and local application witness |
| `verified_rt/spec.rs` | Shared authority handles, their agreement with the controller, and the views used by refinement |
| `verified_rt/refinement.rs` | Derive sequential results and stored values from joined workers' proofs |
| `verified_rt/deterrt.rs` | `DeterRt` admission interface, owned `PreparedTask`, and generic submission |
| `verified_rt/local.rs` | Local `DeterRt` implementation: controller, registration history, store, and authorities |
| `verified_rt/liveness.rs` | The `DeterministicRuntime` implementation: `finish` joins tasks under a frontier invariant, then applies `lemma_serial_values` |
| `verified_rt/runtime.rs` | One run handle: pool, `Local` backend, and one handle per spawned task; public `new`, `next_task_id`, `spawn`, and `spawn_detached` contracts |
| `verified_rt/task/mod.rs` | Task handles, public standalone join, and joining with the local registration state |
| `verified_rt/task/spec.rs` | Successor slots and the worker's committed-writes contract |
| `verified_rt/task/completion.rs` | Completion evidence, its sole constructor, and successor publication |
| `verified_rt/task/spawn.rs` | Submit a prepared task; the common worker acquires inputs, executes, commits, and publishes |
| `verified_rt/vdc/controller.rs` | Controller construction, task-ID allocation, and cell creation |
| `verified_rt/vdc/cells.rs` | Task registration: handoff cells and the `VdcState` update |
| `verified_rt/vdc/task_spec.rs` | Task input validation |
| `verified_rt/vdc/spec.rs` | Task-input and registered-view specifications; `VdcState` and its transitions |
| `verified_rt/vdc/proof.rs` | Lemmas over task input, the registered view, and the registration log |
| `verified_rt/authority_protocol.rs`, `authority_cell.rs` | One-shot transfer of exact permits inside one store; the cell's `VersionedDependency` implementation |
| `verified_rt/pool.rs`, `signal.rs`, `store.rs` | Worker completion contracts, async signals, and shared store state |
| `verified_optimistic_rt/mod.rs` | Public epoch output and the closed views over its private completion evidence |
| `verified_optimistic_rt/spec.rs` | Committed-execution predicates and their history projection, shared by the validator and serial refinement |
| `verified_optimistic_rt/validator.rs` | Join speculation in input order, drive validation and retries, apply ordered writes to the epoch-local committed store, and build the epoch output |
| `verified_optimistic_rt/workers.rs` | Submit speculation and recover exclusive storage ownership |
| `verified_optimistic_rt/speculation/mod.rs` | The `ReadView` view; speculate through the trusted `invoke_task`, track reads, and preserve task outputs as execution evidence |
| `verified_optimistic_rt/speculation/spec.rs` | The no-panic assumption, the view definition, and `invoked_as` |
| `verified_optimistic_rt/refinement.rs` | State the sequential-history and serial-result theorems |
| `verified_optimistic_rt/runtime.rs` | One run handle: pool, shared store, epoch-local committed store, and the in-flight epoch; `submit` queues a task and, once the epoch reaches its size, seals it and returns its results; the `DeterministicRuntime` implementation, whose `finish` seals a partial epoch |
| `verified_optimistic_rt/validation.rs` | Check that the epoch-local committed store holds no object in the read set |
| `verified_optimistic_rt/store.rs` | Trusted sharded `HashMap` storage with one value entry per object |
| `distributed/versioned_dependency/mod.rs` | `RemoteSlot`, the `VersionedDependency` of one version between two stores over a link |
| `distributed/versioned_dependency/link.rs` | Trusted channel between nodes |
| `distributed/proxy/mod.rs` | `Proxy`: one store instance that runs forwarded transactions with the pessimistic worker, asks other proxies for inputs, and relays slots to and from them |
| `distributed/proxy/runtime.rs` | Remote `DeterRt` implementation: allocate cells and request inputs for a forwarded task |
| `distributed/proxy/slots.rs` | The slot table: one cell per (object, version) of an instance, with its unclaimed capabilities |
| `distributed/proxy/spec.rs` | What a proxy accepts and what it promises: requests, slot messages, initial permits, events, and a transaction's committed result |
| `unverified_rt/` | Separate asynchronous implementation, outside the checked theorem |
| `shared/commit_store.rs` | `CommitStore` and `OptimisticCommitStore` traits shared by the runtimes |
| `shared/fxhash.rs` | One ordinary Rust hasher source shared by the runtimes |
| `shared/worker_pool.rs` | Fixed worker threads, input queue, local executors, and shutdown shared by both pool adapters |

The [design book](design.md) explains the access-permit mechanism and store API.
Its [shared runtime interface](design.md#shared-local-and-remote-runtime-interface) explains the Timely-inspired allocation boundary and current transport scope.
See the [task contract](task-semantics.md) for assumptions about shared store state and the [trust inventory](verus-tcb.md) for the scope of verification.
The [refinement implementation plan](refinement-plan.md) records the GSM design, implementation stages, and acceptance criteria.

`framework/spec/` defines the registration log, task value semantics, sequential histories, and reference outputs without importing their proofs.
`framework/proof/` proves the model lemmas and conditional value refinement.
Permission ownership and executable commits remain separate modules.
Runtime proofs stay with the components whose ownership rules they enforce.
Each runtime's `refinement.rs` connects its execution evidence to the shared reference model.

This layout separates responsibilities; it does not classify whole directories as trusted or verified.
For example, `framework/store.rs` contains both trusted storage operations and verified access checks.
The trust inventory identifies the assumptions used by verified callers.
A file-level `verus::trusted` attribute classifies wholly trusted files instead; `scripts/verus-line-count.sh` reports the resulting [trusted lines](verus-tcb.md#counting-trusted-lines) per file.

## Tests and benchmarks

| Location | Purpose | Command |
|---|---|---|
| `tests/*.rs` | Tokio implementation tests | `cargo test` |
| `tests/verified_runtime/suite.rs`, `smoke.rs` | Verified runtime entry point and dependency-runtime tests | `scripts/verus-test.sh` |
| `tests/verified_runtime/optimistic.rs` | Validation, retries, ordered commits, and epoch completion | Included in the smoke suite |
| `tests/verified_runtime/refinement.rs` | Verified two-object refinement integration test, including a task with no accesses | Included in the smoke suite |
| `tests/verified_runtime/proxy_e2e.rs` | Two proxies in one process: a transaction's input arrives through a remote slot, in each arrival order | Included in the smoke suite |
| `tests/verus/` | Valid controls and intentionally rejected callers | `scripts/verus-negative-tests.sh` |
| `tests/mutations/` | Source patches that break application evidence, storage, ownership, read tracking, retries, completion, versioned dependency, or the proxy | `scripts/verus-mutation-tests.sh`, also included in `scripts/verus-test.sh` |
| `benches/throughput.rs` | Joinable verified-runtime throughput run | `scripts/verus-bench.sh` |
| `benches/compare.rs` | Offered-load comparison of verified and unverified pessimistic and optimistic runtimes, and Block-STM | `scripts/verus-compare.sh` |
| `benches/support/optimistic.rs` | Epoch and Block-STM block adapters for the existing generated accesses, arrival schedule, and timing | Included by the comparison benchmark |
| `benches/support/workload.rs`, `runner.rs` | Shared workload generation, timing, and benchmark scheduling | Used by the benchmark entry points |
| `tests/support/runtime.rs` | Shared synchronous setup and submission helpers | Included by tests and benchmarks |

Harness setup and benchmark scheduling are outside checked caller reasoning.
The refinement example verifies its actual calls.
Keeping harnesses outside `verified_rt/` makes this distinction visible and avoids including timing and workload code in core verification.

The mutation runner verifies each unchanged entry point before applying its mutation patches.
Each mutation starts from a fresh copy of that verified source.
The runner requires verification failure and the error named in the patch's first line, reported in the named file.

To add a mutation, put a unified `.patch` file in the group with the required entry point.
Start the patch with `# expect: <file>: <message>`, for example `# expect: framework/commit.rs: postcondition not satisfied`.
The runner discovers every patch in each listed group.
Create another group when the entry point differs.
Use paths relative to the repository root, with `a/` and `b/` prefixes, and include unchanged context around each edit.
Patches must match all context lines; update a patch when changes to nearby source prevent it from applying.
Run `scripts/verus-mutation-tests.sh` to check the controls and all mutation cases.

A rejection or mutation check belongs here only if a plausible regression could make it pass.
Verus checks code against its specification, not whether that specification is strong enough, so a spec fact that no later proof uses needs a check here.
A check adds nothing when it only negates a fact the control already proves, or removes a precondition the body needs.

The comparison benchmark uses jemalloc for every runtime.
Under glibc malloc, worker threads free dispatcher allocations through the dispatcher's arena lock, which limited unverified pessimistic submission to about 200k requests/s.
jemalloc keeps freed pages resident, because faulting purged pages back in added millisecond tail latency at moderate load.
Pessimistic benchmark task bodies perform calibrated work and return no store updates; those runners do not measure access-check scanning overhead.
The optimistic adapters record the same accessed keys as reads and buffered writes with unit values, so validation detects conflicts without an application payload.
`--epoch-sizes` bounds optimistic epochs, which execute in input order on a reused worker pool and store with the existing arrival schedule.
Each epoch starts after its last request arrives, and its sampled latencies end when `run_epoch` returns.
Both optimistic runners use `InMemoryOptimisticStore`, with capacity reserved for the workload's touched objects.
Each runner commits into a second, empty `InMemoryOptimisticStore`, its epoch-local committed store, and merges it into the store when an epoch ends.
A successful epoch leaves the epoch-local committed store empty, so neither runner clears storage between epochs.
Both runners make the same storage calls to validate and commit each transaction.
Both spawn paths maintain registration history, but benchmark scheduling does not verify its callers, and detached spawns leave no handle for `Runtime::finish` to join.
The Block-STM runner replays the same blocks through `BlockStmRuntime` over one `InMemoryOptimisticStore`.
Its reads wait on unresolved earlier writers, then validation aborts and re-executes any stale reader.
It applies accepted writes after each block, whereas the optimistic runners commit during speculation and merge at epoch end.
Each optimistic runtime uses one helper thread beside its workers: the validator on the calling thread, or Block-STM's dropper thread.
The comparison links the unverified runtimes from the Cargo library with the `aptos-block-stm` feature, so it needs the Aptos submodule.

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
- The redundant `DepState` projection and the uncalled final-version theorem, with its `ExecutionState` model and terminal-permit collection.
  `VdcState::wf` states each registered version as `INITIAL_VERSION` plus its access count.
- The unused version-determinism corollary, sequential prefix-step lemma, task-membership accessor, and sequence comparison helpers.
- The documentation-only Rust correspondence module.
  Its current scope is described in [unverified runtime notes](unverified-runtime.md).

The runtime directories remain separate because their scheduling and build models differ.
`task/completion.rs` keeps the private completion token and its sole constructor together, so that boundary stays auditable in one file.
The worker in `task/spawn.rs` cannot construct the token; the `fabricated_completion` mutation checks this.
The authority protocol and concrete cell remain separate because their proof and substrate roles differ.

Superseded implementation plans and progress records are preserved under `docs/archive/`.
The core design book remains at [docs/design.md](design.md).
`docs/ref/` holds external proof-writing references; the [documentation index](README.md) lists current guides.
