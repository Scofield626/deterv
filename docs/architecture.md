# Repository organization

The directory names `pes` and `opt` stand for pessimistic and optimistic execution.
Choose the build entry point first, then the design category.

| Entry point | Pessimistic | Optimistic | Related code |
| --- | --- | --- | --- |
| [`verify.rs`](../verify.rs) for Verus | [`verified/pes/`](../verified/pes/) | [`verified/opt/`](../verified/opt/) | [Framework](../framework/), [pool contracts](../verified/pool.rs), [theorems](../theorems.rs) |
| [`lib.rs`](../lib.rs) for Cargo | [`unverified/pes/`](../unverified/pes/) | [`unverified/opt/`](../unverified/opt/) | [Rust types](../unverified/types.rs), [worker errors](../unverified/worker_error.rs), [Block-STM adapter](../unverified/block_stm/) |

The Rust API exposes `deterv::unverified::{pes, opt, block_stm}`.
Both builds use [`shared/`](../shared/) for Rust storage traits, hashing, and worker threads.
The [scripts](../scripts/) compile tests and benchmarks against these same runtime modules.
[`build.rs`](../build.rs) checks the [pinned Aptos sources](unverified-runtime.md#pinned-aptos-source) when the `aptos-block-stm` feature is enabled.

## Code ownership

### Framework and theorems

| Location | Responsibility |
|---|---|
| [`framework/types.rs`](../framework/types.rs) | Object, version, task, and authority-identity types |
| [`framework/spec/sequential.rs`](../framework/spec/sequential.rs) | Reference-log accesses and per-object access counts |
| [`framework/spec/task.rs`](../framework/spec/task.rs) | The `Task` and `TaskView` traits, ordered write application, task value contracts, and sequential outputs |
| [`framework/spec/history.rs`](../framework/spec/history.rs) | Transactions, length-indexed replay, and sequential histories |
| [`framework/spec/liveness.rs`](../framework/spec/liveness.rs) | Jobs, runs, their environment, and `eventually_complete`, the liveness statement |
| [`framework/spec/runtime.rs`](../framework/spec/runtime.rs) | `DeterministicRuntime`, the top-level result: finishing gives sequential results and stored values, and every run in the environment reaches a step where `finish` has joined all tasks |
| [`theorems.rs`](../theorems.rs) | The two theorems that name each runtime's `DeterministicRuntime` implementation |
| [`framework/proof/sequential.rs`](../framework/proof/sequential.rs) | Lemmas about access counts and predecessor accesses |
| [`framework/proof/task.rs`](../framework/proof/task.rs) | Conditional value refinement from execution contracts and read agreement, and lemmas on written and stored values |
| [`framework/proof/history.rs`](../framework/proof/history.rs) | The append lemma and the bridge from `replay` to `values_after` |
| [`framework/proof/liveness.rs`](../framework/proof/liveness.rs) | `lemma_eventually_complete`: if each job awaits only earlier jobs, `eventually_complete` holds |
| [`framework/gsm.rs`](../framework/gsm.rs) | Object-version protocol |
| [`framework/permissions.rs`](../framework/permissions.rs) | Exclusive `Permit` ownership and per-object invariants |
| [`framework/commit.rs`](../framework/commit.rs) | Apply writes, advance permits, and bind application evidence |
| [`framework/store.rs`](../framework/store.rs) | Store interfaces, `ReadWrite` and `Optimistic` handle modes, the access-checked `TaskStore` view, and local application witness |

### Verified pessimistic runtime

| Location | Responsibility |
|---|---|
| [`verified/pes/spec.rs`](../verified/pes/spec.rs) | Shared authority handles, their agreement with the controller, and the views used by refinement |
| [`verified/pes/refinement.rs`](../verified/pes/refinement.rs) | Derive sequential results and stored values from joined workers' proofs |
| [`verified/pes/liveness.rs`](../verified/pes/liveness.rs) | The `DeterministicRuntime` implementation: `finish` joins tasks in log order under a frontier invariant, then applies `lemma_serial_values`; `jobs` and `lemma_live` state its liveness |
| [`verified/pes/commit_progress.rs`](../verified/pes/commit_progress.rs) | Trace each input to a producer and prove progress through publication and acquisition |
| [`verified/pes/runtime.rs`](../verified/pes/runtime.rs) | One run handle: pool, store, controller, history, authorities, and one handle per spawned task behind `wf`; public `new`, `next_task_id`, `spawn`, and `spawn_detached` contracts |
| [`verified/pes/task/mod.rs`](../verified/pes/task/mod.rs) | Task handles and their crate-internal join |
| [`verified/pes/task/spec.rs`](../verified/pes/task/spec.rs) | Successor slots and the worker's committed-writes contract |
| [`verified/pes/task/completion.rs`](../verified/pes/task/completion.rs) | Completion evidence, its sole constructor, and successor publication |
| [`verified/pes/task/spawn.rs`](../verified/pes/task/spawn.rs) | Register, execute, and commit each task, then publish its completion |
| [`verified/pes/vdc/controller.rs`](../verified/pes/vdc/controller.rs) | Controller construction, task-ID allocation, and cell creation |
| [`verified/pes/vdc/cells.rs`](../verified/pes/vdc/cells.rs) | Task registration: handoff cells and the `VdcState` update |
| [`verified/pes/vdc/task_spec.rs`](../verified/pes/vdc/task_spec.rs) | Task input validation |
| [`verified/pes/vdc/spec.rs`](../verified/pes/vdc/spec.rs) | Task-input and registered-view specifications; `VdcState` and its transitions |
| [`verified/pes/vdc/proof.rs`](../verified/pes/vdc/proof.rs) | Lemmas over task input, the registered view, and the registration log |
| [`verified/pes/authority_protocol.rs`](../verified/pes/authority_protocol.rs), [`verified/pes/authority_cell.rs`](../verified/pes/authority_cell.rs) | One-shot transfer of exact permits |
| [`verified/pes/signal.rs`](../verified/pes/signal.rs), [`verified/pes/store.rs`](../verified/pes/store.rs) | Async signals and shared store state |

### Verified optimistic runtime

| Location | Responsibility |
|---|---|
| [`verified/opt/mod.rs`](../verified/opt/mod.rs) | Public epoch output and the closed views over its private completion evidence |
| [`verified/opt/spec.rs`](../verified/opt/spec.rs) | Committed-execution predicates and their history projection, shared by the validator and serial refinement |
| [`verified/opt/validator.rs`](../verified/opt/validator.rs) | Join speculation in input order, drive validation and retries, apply ordered writes to the epoch-local committed store, and build the epoch output |
| [`verified/opt/commit_progress.rs`](../verified/opt/commit_progress.rs) | Prove commit progress through ordered joins, validation and a possible retry |
| [`verified/opt/workers.rs`](../verified/opt/workers.rs) | Submit speculation and recover exclusive storage ownership |
| [`verified/opt/speculation/mod.rs`](../verified/opt/speculation/mod.rs) | The `ReadView` view; speculate through the trusted `invoke_task`, track reads, and preserve task outputs as execution evidence |
| [`verified/opt/speculation/spec.rs`](../verified/opt/speculation/spec.rs) | The view definition and `invoked_as` |
| [`verified/opt/refinement.rs`](../verified/opt/refinement.rs) | State the sequential-history and serial-result theorems |
| [`verified/opt/runtime.rs`](../verified/opt/runtime.rs) | One run handle: pool, shared store, epoch-local committed store, and the in-flight epoch; `submit` queues a task and, once the epoch reaches its size, seals it and returns its results; the `DeterministicRuntime` implementation, whose `finish` seals a partial epoch |
| [`verified/opt/validation.rs`](../verified/opt/validation.rs) | Check that the epoch-local committed store holds no object in the read set |
| [`verified/opt/store.rs`](../verified/opt/store.rs) | Trusted sharded `HashMap` storage with one value entry per object |

### Rust runtimes and shared infrastructure

| Location | Responsibility |
|---|---|
| [`unverified/pes/`](../unverified/pes/) | Tokio task submission and per-object notification handoff |
| [`unverified/opt/`](../unverified/opt/) | Speculative epochs, read validation, retries, and ordered commits |
| [`unverified/block_stm/`](../unverified/block_stm/) | Sequential reference runner and optional Aptos scheduler integration |
| [`verified/pool.rs`](../verified/pool.rs) | Worker completion contracts used by both verified runtimes |
| [`shared/commit_store.rs`](../shared/commit_store.rs) | `CommitStore` and `OptimisticCommitStore` traits shared by the runtimes |
| [`shared/fxhash.rs`](../shared/fxhash.rs) | One ordinary Rust hasher source shared by the runtimes |
| [`shared/worker_pool.rs`](../shared/worker_pool.rs) | Fixed worker threads, input queue, local executors, and shutdown shared by both pool adapters |

The [design book](design.md) explains the access-permit mechanism and store API.
See the [task contract](task-semantics.md) for assumptions about shared store state and the [trust inventory](verus-tcb.md) for the scope of verification.
The [refinement implementation plan](refinement-plan.md) records the GSM design, implementation stages, and acceptance criteria.

`framework/spec/` defines the registration log, task value semantics, sequential histories, and reference outputs without importing their proofs.
`framework/proof/` proves the model lemmas and conditional value refinement.
Permission ownership and executable commits remain separate modules.
Runtime proofs stay with the components whose ownership rules they enforce.
Each runtime's `refinement.rs` connects its execution evidence to the shared reference model.

A single file can contain both trusted and verified code.
For example, `framework/store.rs` contains both trusted storage operations and verified access checks.
The trust inventory identifies the assumptions used by verified callers.
A file-level `verus::trusted` attribute marks wholly trusted files. `scripts/verus-line-count.sh` reports the resulting [trusted lines](verus-tcb.md#counting-trusted-lines) per file.

### Distributed execution

[`distributed/remora/`](../distributed/remora/) implements the Remora protocol under `deterv::distributed::remora`.
The [primary](../distributed/remora/primary/) assigns object versions and sends transactions to [proxies](../distributed/remora/proxy/), which fetch inputs and execute transactions.

[`distributed/deterrt/`](../distributed/deterrt/) is a separate Rust crate that runs the same task lifecycle locally or across workers.
Its remote backend reuses Remora's [TCP transport](../distributed/remora/networking/) and defines its own task and transfer messages.
Both implementations are outside the Verus entry point.

Run the following checks from the repository root. The [DeterRt guide](../distributed/deterrt/README.md#run) also shows how to run a task chain on both backends.

```sh
cargo test --locked --no-default-features --lib distributed::remora
cargo test --locked --manifest-path distributed/deterrt/Cargo.toml
```

## Tests and benchmarks

| Location | Purpose | Command |
|---|---|---|
| [`tests/unverified/pes.rs`](../tests/unverified/pes.rs), [`tests/unverified/opt.rs`](../tests/unverified/opt.rs) | Rust implementations | `cargo test --test pes --test opt` |
| [`tests/unverified/block_stm/`](../tests/unverified/block_stm/) | Sequential interface and concurrent conflict tests | `cargo test --test block_stm_interface --test block_stm_conflicts` |
| [`tests/verified/suite.rs`](../tests/verified/suite.rs), [`tests/verified/pes.rs`](../tests/verified/pes.rs) | Verified suite entry point and pessimistic smoke tests | `scripts/verus-test.sh` |
| [`tests/verified/opt.rs`](../tests/verified/opt.rs) | Validation, retries, ordered commits, and epoch completion | Included in the smoke suite |
| [`tests/verified/refinement.rs`](../tests/verified/refinement.rs) | Verified two-object refinement integration test, including a task with no accesses | Included in the smoke suite |
| [`tests/contracts/`](../tests/contracts/) | Valid controls and intentionally rejected callers | `scripts/verus-negative-tests.sh` |
| [`tests/mutations/`](../tests/mutations/) | Source patches that break application evidence, storage, ownership, read tracking, retries, or completion | `scripts/verus-mutation-tests.sh`, also included in `scripts/verus-test.sh` |
| [`benches/throughput.rs`](../benches/throughput.rs) | Joinable verified-runtime throughput run | `scripts/verus-bench.sh` |
| [`benches/compare.rs`](../benches/compare.rs) | Offered-load comparison of verified and unverified pessimistic and optimistic runtimes, and Block-STM | `scripts/verus-compare.sh` |
| [`benches/tpcc.rs`](../benches/tpcc.rs) | TPC-C on verified pessimistic execution, verified optimistic execution, and Block-STM | `scripts/verus-tpcc.sh` |
| [`benches/support/kv.rs`](../benches/support/kv.rs) | Compare transaction outputs and final values with a sequential reference | Used by TPC-C |
| [`benches/support/opt.rs`](../benches/support/opt.rs) | Epoch and Block-STM block adapters for the existing generated accesses, arrival schedule, and timing | Included by the comparison benchmark |
| [`benches/support/workload.rs`](../benches/support/workload.rs), [`benches/support/pes.rs`](../benches/support/pes.rs) | Shared workload generation, timing, and benchmark scheduling | Used by the benchmark entry points |
| [`tests/verified/harness.rs`](../tests/verified/harness.rs) | Shared synchronous setup and submission helpers | Included by tests and benchmarks |

Harness setup and benchmark scheduling are outside checked caller reasoning.
The refinement example verifies its actual calls.

The [synthetic workload](../unverified/block_stm/workloads/synthetic/main.rs) and [Move workspace](../unverified/block_stm/workloads/move/) check Block-STM against sequential execution.
See the [workload commands](unverified-runtime.md#block-stm-workloads) to run either one.
For a comparison of all five runtimes, use [`benches/compare.rs`](../benches/compare.rs).

### Mutation checks

The mutation runner verifies each unchanged entry point before applying its mutation patches.
Each mutation starts from a fresh copy of that verified source.
The runner requires verification failure and the error named in the patch's first line, reported in the named file.

Group each unified `.patch` file by the source it changes.
[Framework cases](../tests/mutations/framework/) use a minimal crate containing the framework.
[Pessimistic](../tests/mutations/pes/) and [optimistic](../tests/mutations/opt/) cases use `verify.rs` with both runtimes and `theorems.rs`.
Start the patch with `# expect: <file>: <message>`, for example `# expect: framework/commit.rs: postcondition not satisfied`.
The runner discovers every patch in each listed group.
If a trait reports an error in a different file, use `# verify: <file>` to name the file containing the failing function.
Use paths relative to the repository root, with `a/` and `b/` prefixes, and include unchanged context around each edit.
Patches must match all context lines; update a patch when changes to nearby source prevent it from applying.
Run `scripts/verus-mutation-tests.sh` to check the controls and all mutation cases.

A rejection or mutation check belongs here only if a plausible regression could make it pass.
Verus checks code against its specification, not whether that specification is strong enough, so a spec fact that no later proof uses needs a check here.
A check adds nothing when it only negates a fact the control already proves, or removes a precondition the body needs.

### Comparison workloads

Use `--runtimes` with any of `verified`, `unverified`, `verified-optimistic`, `unverified-optimistic`, or `block-stm`.
The first two select the pessimistic implementations. The [comparison script](../scripts/verus-compare.sh) runs all five by default.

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
The Verus test entry is named `suite.rs` to keep Cargo from automatically compiling it as a Rust integration test.
Cargo benchmark discovery is disabled because the benchmark entry points also require Verus.
Use the benchmark scripts listed above to build and run them.

## Proof boundaries

[Task completion](../verified/pes/task/completion.rs) keeps the private completion token and its sole constructor together.
The [worker](../verified/pes/task/spawn.rs) cannot construct the token. The [fabricated completion mutation](../tests/mutations/pes/fabricated_completion.patch) checks this boundary.
The authority protocol defines the transfer rules, and the concrete cell implements the handoff.

See the [documentation index](README.md) for guides and [historical notes](archive/README.md) for earlier designs.
