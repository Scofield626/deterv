# Historical material

These documents describe earlier implementations. Start with the [current repository guide](../architecture.md) and [trust inventory](../verus-tcb.md) for today's proof boundary.
Runtime directory names in these notes follow the current layout where possible.
Retired modules, quoted source, line numbers, test counts, and theorem names refer to the revision under discussion.

| Topic | Records |
| --- | --- |
| Pessimistic execution | [Runtime design](pessimistic-runtime-design.md), [authority cells](pessimistic-authority-cell-design.md) |
| Protocol development | [Authority transfer plan](authority-cell-wiring-option-b.md), [progress](option-b-progress.md), [terminal collection](harvest-wiring-plan.md) |
| Version refinement | [End-to-end plan](end-to-end-refinement.md), [head binding](head-binding-retrofit.md), [progress](head-binding-retrofit-progress.md), [tokenized state machine](tokenized-gsm-plan.md) |
| Value refinement | [Design and implementation notes](value-refinement-design.md) |
| Writing and tooling | [TeX fragments](tex/) and an [early proof repair prompt](verus-proof-repair-prompt.md) |

The former controller files `vdc_exec.rs` and `vdc_model.rs` were split into [task inputs](../../verified/pes/vdc/task_spec.rs), [state and history](../../verified/pes/vdc/spec.rs), [cells](../../verified/pes/vdc/cells.rs), and [controller operations](../../verified/pes/vdc/controller.rs).
The framework now keeps [permissions](../../framework/permissions.rs), [commit operations](../../framework/commit.rs), and the [sequential model](../../framework/spec/) separate.
The [refinement integration test](../../tests/verified/refinement.rs) exercises the current end-to-end theorem.
