# VerusSync Architecture (`sync/`)

This directory is the transition-backed verification track for the dependency
controller executable path. It composes:

1. A VerusSync protocol state machine.
1. A verified executable wrapper over runtime adapters.
1. A refinement bridge back to existing spec theorems.
1. Harnesses that exercise representative interleavings.

## 1. Layered Composition

### Layer 0: Shared Domain + Existing Spec Theorems

Inputs reused from the rest of the codebase:

- `types.rs`: `ObjId`, `SeqNum`, `ObjKey`, `TaskId`, `NotifyState`.
- `get_prior_deps.rs`: reference postcondition shape (`get_prior_deps_post`) and helper lemmas.
- `task_ordering.rs`: ordering model (`TaskState`) and ordering-preservation lemmas.
- `next_writer.rs`, `refinement.rs`, `lifting.rs`, `sequential_model.rs`: existing refinement/determinism theorem path.

`sync/` does not replace these; it connects executable code to them.

### Layer 1: Protocol Transition Semantics (`sync/vdc_sm.rs`)

`VdcSM` is the authoritative transition model via `tokenized_state_machine!`.

State fields:

- `initial_version: SeqNum`
- `next_writer: Map<ObjKey, TaskId>`
- `notify_state: Map<ObjKey, NotifyState>`
- `task_predecessors: Map<TaskId, Set<ObjKey>>`
- `completed_tasks: Set<TaskId>`

Transitions:

- `register_next_key(task_id, key)`
- `register_task_deps(task_id, deps)`
- `complete_and_signal(task_id, next_keys)`

Reusable sync predicates:

- `ordering_preserved(s)`
- `next_writer_extends(old, new)`

### Layer 2: Trusted Runtime Boundary (`sync/runtime_adapters.rs`)

Adapters isolate unverified runtime internals from protocol proofs:

- `TrustedMapAdapter`
- `TrustedNotifyAdapter`

They expose executable operations (`entry_or_insert_exec`, `contains_exec`,
`register_exec`, `notify_one_exec`) and proof-only constructors
(`stub_for_proof`) for non-executing proof contexts.

### Layer 3: Verified Executable Wrapper (`sync/vdc_exec.rs`)

`VerifiedVdcExec` is the main composition point:

- Runtime handles: `map_rt`, `notify_rt`.
- Ghost state ownership: `inst` + tracked tokens for all `VdcSM` fields.

Core structure:

- Constructors:
  - `initialize_for_proof`
  - `initialize_for_exec`
- Consistency invariant:
  - `token_coherent()`

Transition-backed methods (proof-only steps):

- `register_next_key_step`
- `register_task_deps_step`
- `complete_and_signal_step`

Linearized executable methods (`atomic_with_ghost!`):

- `register_next_key_linearized`
- `register_task_deps_linearized`
- `complete_and_signal_linearized`
- `get_prior_dependency_and_update_linearized`

Multi-object helper stack:

- `apply_next_version_keys_for_objects_step`
- `apply_next_version_keys_for_objects_tokens_step`
- `get_prior_dependency_and_update_tokens_core`
- `get_prior_dependency_and_update_tokens_step`

Executable compatibility function:

- `get_prior_dependency_and_update_exec` (preserves ignore-flag behavior).

### Layer 4: Refinement Bridge (`sync/refines_spec.rs`)

This layer connects `VdcSM::State` to existing spec abstractions.

Abstraction functions:

- `abs_dep_controller(s) -> DependencyControllerSpec`
- `abs_task_state(s) -> TaskState`

Transition-shape abstractions:

- `dep_after_register_next_key`
- `task_after_register_next_key`
- `task_after_register_task_deps`
- `task_after_complete_and_signal`

Key bridge lemmas:

- Transition correspondence:
  - `lemma_dep_after_register_next_key_refines_entry_helper`
  - `lemma_task_after_register_next_key_refines_task_transition`
  - `lemma_task_after_register_task_deps_refines_task_transition`
  - `lemma_task_after_complete_and_signal_refines_task_transition`
- Monotonicity and precondition alignment:
  - `lemma_dep_after_register_next_key_monotone`
  - `lemma_sync_register_task_deps_pre_refines_task_pre`
  - `lemma_sync_complete_and_signal_pre_refines_task_pre`
- Ordering and theorem reuse:
  - `lemma_task_after_complete_and_signal_preserves_ordering_from_sync`
  - `lemma_abs_task_state_ordering_from_sync`
  - `lemma_sync_state_reuses_existing_refinement_path`

### Layer 5: Scenario Harnesses (`sync/harness.rs`)

Harnesses are grouped by purpose:

- Basic transition/wrapper sanity:
  - `harness_register_next_key_transition`
  - `harness_wrapper_register_next_key_transition`
  - `harness_wrapper_dependency_flow`
  - `harness_wrapper_register_next_key_linearized_exec`
  - `harness_wrapper_linearized_dependency_flow_exec`
- Multi-object `get_prior_dependency_and_update`:
  - `harness_multi_object_get_prior_step`
  - `harness_wrapper_linearized_get_prior_exec`
  - concrete ignore-flag variants
- Interleaving safety:
  - `harness_two_tasks_same_object_ordering_safety`
  - `harness_overlapping_write_set_ordering_safety`
  - `harness_independent_objects_non_interference`

## 2. Hierarchical Proof/Exec Flows

### Flow A: Single-step transition + linearization

`register_next_key_linearized` composition:

1. Runtime side effects via adapters (`entry_or_insert_exec`, `register_exec`).
1. `atomic_with_ghost!` linearization point.
1. Inside atomic block: `VdcSM::register_next_key` token transition.
1. Ensures prove post-state facts over tracked tokens.

The same pattern is used for `register_task_deps_linearized` and
`complete_and_signal_linearized`.

### Flow B: Multi-object dependency update

`get_prior_dependency_and_update_linearized` composition:

1. Runtime entry point creates atomic linearization region.
1. Delegates to `get_prior_dependency_and_update_tokens_core`.
1. Core function:
   - derives spec result from existing model (`DependencyControllerSpec`),
   - applies `register_next_key` transitions across objects when `!ignore_next`,
   - proves `get_prior_deps_post` against old/new token maps.
1. Returns ghost `(prior_keys, next_keys)` with proven postcondition.

### Flow C: Reuse existing determinism theorem chain

`lemma_sync_state_reuses_existing_refinement_path` composition:

1. Translate sync ordering to `TaskState` ordering (`lemma_abs_task_state_ordering_from_sync`).
1. Apply existing lifting theorem (`lifting::lemma_per_object_properties_lift_to_refinement`).
1. Conclude sync abstraction equals sequential execution.

## 3. Reading Order

If you are new to this directory, read in this order:

1. `sync/vdc_sm.rs` (protocol semantics).
1. `sync/vdc_exec.rs` (wrapper + linearization strategy).
1. `sync/refines_spec.rs` (bridge into existing theorem stack).
1. `sync/harness.rs` (usage examples and interleaving checks).
1. `sync/runtime_adapters.rs` (trusted boundary details).

## 4. Verification Command

From repository root:

```bash
verus --crate-type lib mod.rs
```
