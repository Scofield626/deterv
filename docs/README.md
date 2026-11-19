# Documentation

- [Design book](design.md) — the core design, store API, and refinement argument.
- [Repository organization](architecture.md) — directory ownership, build entry points, tests, and benchmarks.
- [Task/store contract and value refinement](task-semantics.md).
- [Refinement implementation plan](refinement-plan.md) — GSM design, implementation stages, and acceptance criteria.
- [Trusted-code inventory](verus-tcb.md).
- [Unverified Tokio runtime](unverified-runtime.md).
- [Verified optimistic runtime under contention](verified_opt_perf_optimization.md) — hot-set, inline-rerun, and epoch-size measurements against Block-STM.
- [Coding style](coding-style.md).
- [Lessons from Anvil](anvil-lessons.md) — Anvil's coding and proof patterns, and which ones deterv should adopt.
- [Lessons from CortenMM](cortenmm-lessons.md) — CortenMM's split of a lock-protocol proof from sequential operation proofs, and what deterv should take from it.
- [Tutorial: verifying sequential execution](tutorial/sequential_exec.rs) — a trace checker and a single-threaded map with a ghost history; run `verus docs/tutorial/sequential_exec.rs --no-cheating`.
- [Lessons from Verified Node Replication](vnr-lessons.md) — structure to adopt, status, and refactoring order.

The [archive](archive/) contains superseded implementation plans and progress records.
Their old paths, theorem names, and verification counts describe earlier implementations.
The design book remains at `docs/design.md`.

[References](ref/) contains Verus notes and external refinement material.
The `.tex` files here are paper drafts and listing support.
