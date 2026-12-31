# DeterV documentation

Start with the [quick start](../README.md#quick-start) to run the code or the [repository guide](architecture.md) to find a module, test, or benchmark.

## Implementation and proof

| Guide | What it covers |
| --- | --- |
| [Design](design.md) | Per-object permits, the commit contract, and pessimistic execution |
| [Commit-point liveness](liveness.md) | Progress through predecessor handoffs and ordered validation, including the one-retry bound |
| [Task and storage contract](task-semantics.md) | Assumptions for deterministic results and final stored values |
| [Refinement plan](refinement-plan.md) | The object-version state machine, implementation stages, and acceptance criteria |
| [Trusted-code inventory](verus-tcb.md) | Storage, scheduling, and other operations the proofs assume |
| [Unverified runtimes](unverified-runtime.md) | Rust APIs, the Aptos integration, and Move transactions |
| [Distributed execution](architecture.md#distributed-execution) | The Remora port and the [DeterRt prototype](../distributed/deterrt/README.md) for local and remote workers |
| [Optimistic performance](optimistic-performance.md) | Hot objects, inline retries, and epoch sizes under contention |
| [Coding style](coding-style.md) | Guidelines for changing Rust and Verus code |

The [sequential execution tutorial](tutorial/sequential_exec.rs) verifies a trace checker and a single-threaded map with a ghost history.
Run it from the repository root with `verus docs/tutorial/sequential_exec.rs --no-cheating`.

## References and history

- [Verus projects](references/verus-projects.md) and [proof patterns](references/verus-patterns.md) collect examples from verified systems.
- The [IronKV](references/ironkv-refinement.md) and [Node Replication](references/node-replication-refinement.md) studies explain two approaches to refinement.
- Notes on [Anvil](references/anvil-lessons.md), [CortenMM](references/cortenmm-lessons.md), and [Verified Node Replication](references/vnr-lessons.md) discuss how their techniques apply to DeterV.
- The [archive](archive/README.md) preserves earlier designs, progress reports, and TeX fragments. Its retired modules, counts, and theorem names describe earlier revisions.
