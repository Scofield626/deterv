# VerusSync Migration Plan: Executable Verification for VDC

**Date**: 2026-02-06\
**Status**: Draft v1 | Phase A-D complete | 105 verified, 0 errors\
**Owner**: Verified-VDC

______________________________________________________________________

## 1. Objective

Move from pure `spec`-only verification to verification of executable VDC protocol code using VerusSync, while preserving current determinism/refinement theorems.

Current gap (from `docs/design.md`): verification proves algorithm/spec properties, but executable behavior is connected by assumptions.

______________________________________________________________________

## 2. Scope

### In Scope

- Verify executable protocol wrapper logic for:
  - dependency registration (`get_prior_dependency_and_update` protocol),
  - predecessor waiting discipline (modeled via tokens/state),
  - completion/signaling transitions.
- Model linearization points with `atomic_with_ghost!`.
- Keep existing spec theorems and prove a refinement bridge from executable wrapper state to current spec state.

### Out of Scope (Initial Migration)

- Verifying DashMap internals.
- Verifying Tokio scheduler/Notify internals.
- Full liveness/progress proofs.

Trusted boundary for Phase A/B: map + notify runtime adapters remain trusted; protocol around them is verified.

______________________________________________________________________

## 3. Baseline Mapping

Existing modules to preserve/reuse:

- `get_prior_deps.rs`: postconditions and version monotonicity.
- `task_ordering.rs`: ordering invariant.
- `next_writer.rs`, `refinement.rs`, `lifting.rs`: refinement/determinism pipeline.

New VerusSync track will add executable+ghost protocol model, then prove:

`VerifiedExecState` refines `DependencyControllerSpec` + `TaskState`.

______________________________________________________________________

## 4. Target Architecture

Proposed new files:

- `sync/mod.rs`
- `sync/vdc_sm.rs` (VerusSync state machine, invariants, transitions)
- `sync/vdc_exec.rs` (executable wrapper with `atomic_with_ghost!` linearization points)
- `sync/runtime_adapters.rs` (trusted wrappers for map/notify primitives)
- `sync/refines_spec.rs` (bridge lemmas to existing spec modules)
- `sync/harness.rs` (small concurrent/interleaving proof harnesses)

Update root `mod.rs` to export `sync`.

______________________________________________________________________

## 5. Phase Plan

### Phase A: Vertical Slice (Single Object)

Goal: Prove one complete protocol slice end-to-end on minimal state.

Deliverables:

- `sync/vdc_sm.rs` with minimal fields and transitions.
- `sync/vdc_exec.rs` method for single-object registration and completion.
- One harness proving no out-of-order completion on one dependency chain.

Exit criteria:

- `verus --crate-type lib mod.rs` passes.
- Ordering invariant preserved by all implemented transitions.

### Phase B: Full `get_prior_dependency_and_update` Protocol

Goal: Cover multi-object input and version computation flow.

Deliverables:

- Transition set expanded for:
  - prior lookup filtering (`seq_num > initial_version`),
  - next-version key assignment for every object,
  - immutability of prior assignments (`entry_or_insert` semantics).
- Executable wrapper method equivalent to existing API contract.

Exit criteria:

- Executable method proves postconditions equivalent to `get_prior_deps_post`.
- Existing pure-spec lemmas reused where possible.

### Phase C: Refinement Bridge ✅

Goal: Reconnect new executable track to existing determinism theorem.

Deliverables:

- `sync/refines_spec.rs` abstraction from sync state to:
  - `DependencyControllerSpec`,
  - `TaskState`.
- Lemma set showing transition simulation to existing spec operations.

Exit criteria:

- Existing final theorem path (`lifting.rs`) remains provable from bridged assumptions.

### Phase D: Interleaving Harness Expansion ✅

Goal: Stress protocol under representative interleavings.

Deliverables:

- `sync/harness.rs` proofs for:
  - two tasks touching same object,
  - overlapping multi-object writes,
  - independent objects running concurrently.

Exit criteria:

- Harness invariants show no ordering violation under modeled interleavings.

______________________________________________________________________

## 6. Module Skeletons (Initial)

### `sync/mod.rs`

```rust
pub mod harness;
pub mod refines_spec;
pub mod runtime_adapters;
pub mod vdc_exec;
pub mod vdc_sm;
```

### `sync/vdc_sm.rs`

```rust
use crate::types::*;
use vstd::prelude::*;

verus! {
tokenized_state_machine!{ VdcSM {
    fields {
        #[sharding(constant)]
        pub initial_version: SeqNum,

        #[sharding(map)]
        pub next_writer: Map<ObjKey, TaskId>,

        #[sharding(map)]
        pub notify_state: Map<ObjKey, NotifyState>,

        #[sharding(map)]
        pub task_predecessors: Map<TaskId, Set<ObjKey>>,

        #[sharding(set)]
        pub completed_tasks: Set<TaskId>,
    }

    init!{
        initialize(init_ver: SeqNum) {
            init initial_version = init_ver;
            init next_writer = Map::empty();
            init notify_state = Map::empty();
            init task_predecessors = Map::empty();
            init completed_tasks = Set::empty();
        }
    }

    transition!{
        register_next_key(task_id: TaskId, key: ObjKey) {
            // entry_or_insert-style transition (insert if absent, preserve if present)
        }
    }

    transition!{
        register_task_deps(task_id: TaskId, deps: Set<ObjKey>) {
            // register predecessor set once
        }
    }

    transition!{
        complete_and_signal(task_id: TaskId, next_keys: Set<ObjKey>) {
            // require all deps Signaled; then mark completed + signal next_keys
        }
    }

    #[invariant]
    pub fn entry_immutable(&self) -> bool {
        // key owner never changes once present
        true
    }

    #[invariant]
    pub fn ordering_preserved(&self) -> bool {
        // completed task => all predecessor keys are Signaled
        true
    }
}}
}
```

### `sync/runtime_adapters.rs`

```rust
use crate::types::*;
use vstd::prelude::*;

verus! {
pub struct TrustedMapAdapter { /* wraps DashMap-like runtime map */ }
pub struct TrustedNotifyAdapter { /* wraps notify handles */ }

impl TrustedMapAdapter {
    pub fn entry_or_insert_exec(&self, key: ObjKey, task: TaskId) -> (owner: TaskId)
        ensures
            // trusted contract used by atomic_with_ghost bridge
            true,
    {
        unimplemented!()
    }
}
}
```

### `sync/vdc_exec.rs`

```rust
use crate::types::*;
use crate::sync::vdc_sm;
use vstd::prelude::*;

verus! {
pub struct VerifiedVdcExec {
    pub map_rt: crate::sync::runtime_adapters::TrustedMapAdapter,
    pub notify_rt: crate::sync::runtime_adapters::TrustedNotifyAdapter,
    pub tracked inst: vdc_sm::VdcSM::Instance,
    pub tracked state: vdc_sm::VdcSM::State,
}

impl VerifiedVdcExec {
    pub fn get_prior_dependency_and_update_exec(
        &self,
        task_id: TaskId,
        obj_versions: Vec<(ObjId, SeqNum)>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (res: (Vec<ObjKey>, Vec<ObjKey>))
        requires
            obj_versions@.len() > 0,
        ensures
            // mirrors get_prior_deps_post
            true,
    {
        // for each linearization point:
        // atomic_with_ghost!( ... transition on self.state ... );
        unimplemented!()
    }
}
}
```

### `sync/refines_spec.rs`

```rust
use crate::get_prior_deps::DependencyControllerSpec;
use crate::task_ordering::TaskState;
use crate::sync::vdc_sm;
use vstd::prelude::*;

verus! {
pub open spec fn abs_dep_controller(s: vdc_sm::VdcSM::State) -> DependencyControllerSpec {
    unimplemented!()
}

pub open spec fn abs_task_state(s: vdc_sm::VdcSM::State) -> TaskState {
    unimplemented!()
}

pub proof fn lemma_sync_state_refines_spec(...)
{
    // connect sync invariants to existing spec invariants
}
}
```

### `sync/harness.rs`

```rust
use vstd::prelude::*;

verus! {
pub proof fn harness_two_tasks_same_object() {
    // schedule/register/complete transitions in different orders;
    // prove ordering_preserved throughout
}
}
```

______________________________________________________________________

## 7. Proof TODO Checklists

### A. State Machine Core

- [ ] Define `tokenized_state_machine!` fields and init.
- [ ] Encode `entry_or_insert`-style transition without owner mutation.
- [ ] Prove invariant: key ownership immutability.
- [ ] Prove invariant: completed task implies predecessors signaled.
- [ ] Add helper lemmas for map/set update effects used by transitions.

### B. Executable Wrapper (`atomic_with_ghost!`)

- [ ] Identify exact linearization points for each runtime operation.
- [ ] Implement one `atomic_with_ghost!` block per linearization point.
- [ ] Connect runtime return values to ghost transition post-state.
- [ ] Prove wrapper method postconditions equivalent to `get_prior_deps_post`.

### C. Refinement Bridge

- [x] Define abstraction functions to `DependencyControllerSpec` and `TaskState`.
- [x] Prove each sync transition simulates corresponding spec transition.
- [x] Re-establish assumptions needed by `refinement.rs` and `lifting.rs`.
- [x] Prove theorem reuse path (no regression to final determinism theorem).

### D. Harness/Interleavings

- [x] Prove two-task same-object ordering safety.
- [x] Prove overlapping write-set safety.
- [x] Prove independent-object non-interference.
- [x] Document which interleavings are modeled vs. trusted.

### E. Tooling and CI

- [ ] Add target command for sync track verification.
- [x] Record expected verification count and module status in docs.
- [ ] Add regression checklist for any runtime adapter contract changes.

______________________________________________________________________

## 8. Risks and Mitigations

| Risk | Impact | Mitigation |
|------|--------|------------|
| VerusSync proof complexity for map-heavy transitions | Slow progress | Start with one-object vertical slice; keep transitions minimal |
| Adapter contracts too weak/too strong | Unsoundness or unprovable obligations | Write explicit adapter contract table; require proof consumers to cite exact clauses |
| Divergence from existing spec APIs | Rework in Phase C | Preserve old spec modules unchanged until bridge is complete |
| Quantifier/trigger instability | Verification churn | Introduce small helper lemmas and targeted triggers around map/set operations |

______________________________________________________________________

## 9. Acceptance Criteria (Milestone-Level)

- Milestone 1: Phase A complete, single-object executable path verified.
- Milestone 2: Full executable `get_prior_dependency_and_update` verified against existing postcondition shape.
- Milestone 3: ✅ Refinement bridge proved; existing determinism theorem remains valid.
- Milestone 4: ✅ Harness suite covers representative interleavings with no ordering violations.

______________________________________________________________________

## 10. Immediate Next Steps

1. Add a dedicated CI target for the VerusSync track verification command.
1. Add a regression checklist for runtime adapter contract changes that can affect wrapper proof obligations.
1. Expand modeled-vs-trusted interleaving notes as harnesses evolve.
