# Engineering Plan: Verified-VDC

**Last Updated**: 2026-02-04\
**Status**: ✅ Phase 1 Complete | 🔶 Phase 2 Scaffolding Complete (Proof Bodies Pending)\
**Methodology**: Spec-Driven Development

______________________________________________________________________

## Project Goal

Build a formally verified dependency controller for deterministic execution systems, following an incremental refinement approach:

- **Phase 1** ✅ **Complete**: Verify dependency controller component correctness
- **Phase 2** 🔶 **Scaffolding Complete**: Refinement proof structure defined, core proof bodies pending

______________________________________________________________________

## Current State Assessment

### Verification Results

```text
verification results:: 54 verified, 0 errors
```

> [!IMPORTANT]
> 54 specs verified means the **proof structure** is sound. However, 8 core proof bodies use `assume` statements and require completion.

### Phase 2 Proof Status

| Proof | Status | File |
|-------|--------|------|
| `lemma_sequential_step_preserves_well_formed` | ✅ **Proven** | sequential_model.rs |
| `lemma_sequential_execution_version_monotonic` | ✅ **Proven** | sequential_model.rs |
| `lemma_dependency_controller_preserves_monotone` | ✅ **Proven** | next_writer.rs |
| **`lemma_concurrent_step_simulates_sequential`** | ⚠️ Axiom 1 | refinement.rs:161 |
| `lemma_initial_abstraction` | ✅ **Proven** | refinement.rs |
| `lemma_refinement_invariant_preserved` | ⚠️ Axiom 2 | refinement.rs:367 |
| **`lemma_per_object_properties_lift_to_refinement`** | ⚠️ Axiom 3 | lifting.rs:162 |
| **`theorem_deterministic_execution`** | ⚠️ Axiom 4 | lifting.rs:206 |

### Module Breakdown

| Module | LOC | Purpose | Status |
|--------|-----|---------|--------|
| `types.rs` | 96 | Abstract types | ✅ Phase 1 |
| `concurrent_map.rs` | 174 | Linearizable map specification | ✅ Phase 1 |
| `get_prior_deps.rs` | ~600 | Core dependency tracking | ✅ Phase 1 (1 axiom) |
| `task_ordering.rs` | ~220 | Async task ordering | ✅ Phase 1 (1 axiom) |
| `sequential_model.rs` | ~300 | Sequential execution model | ✅ Specs, 🔶 2 proof bodies |
| `next_writer.rs` | ~250 | Next-writer abstraction | ✅ Specs, 🔶 1 proof body |
| `refinement.rs` | ~310 | Forward simulation | ✅ Specs, ⚠️ 3 proof bodies |
| `lifting.rs` | ~270 | Global lifting lemma | ✅ Specs, ⚠️ 2 proof bodies |

______________________________________________________________________

## Phase 1: Foundation ✅ Complete

### Completed Jobs

- ✅ Prove sequence max properties (structural induction)
- ✅ Prove version monotonicity (arithmetic reasoning)
- ✅ Prove sequence construction properties (3 induction proofs)
- ✅ Complete main postcondition (`lemma_get_prior_deps_satisfies_post`)
- ✅ Document 2 axioms with soundness justification

### Phase 1 Axioms (2 total)

1. **vstd fold_left equivalence** - `get_prior_deps.rs:113`
1. **Task ordering preservation** - `task_ordering.rs:196`

______________________________________________________________________

## Phase 2: Refinement 🔶 In Progress

### What's Done

- ✅ **Sequential Model** - `Transaction`, `ExecutionState`, `sequential_execution` defined
- ✅ **Next-Writer Abstraction** - `has_capability_for_key`, `next_writer_monotone` defined
- ✅ **Forward Simulation Structure** - `abstraction`, `step_corresponds`, `refinement_invariant` defined
- ✅ **Main Theorem Statement** - `theorem_deterministic_execution` stated correctly

### What's Missing

#### Priority 1: Core Proof Bodies

| Proof to Complete | Difficulty | Approach |
|-------------------|------------|----------|
| `lemma_initial_abstraction` | Easy | Show `Map::new(false, _) == Map::empty` |
| `lemma_sequential_step_preserves_well_formed` | Easy | Unfold `update_versions_for_transaction` |
| `lemma_concurrent_step_simulates_sequential` | **Hard** | Requires connecting abstraction to Phase 1 postconditions |
| `lemma_per_object_properties_lift_to_refinement` | **Hard** | Requires true inductive structure |

#### Priority 2: Structural Gaps

1. **Transaction-to-Phase1 Connection**

   - Need: `transaction_from_task_execution` spec
   - Purpose: Ground `Transaction` in actual task execution output

1. **Fix Abstraction Function**

   - Issue: `choose` over infinite domain in `max_committed_version_for_object`
   - Fix: Iterate over finite map domain instead

1. **Add Missing Lemmas**

   - `lemma_get_prior_deps_establishes_capabilities`
   - `lemma_log_take_unfold` (for induction)

#### Priority 3: Inductive Framework

- Current `lemma_per_object_properties_lift_to_refinement` claims induction but has no recursive structure
- Need: Actual induction on `executed_prefix_len` with:
  - Base case: call `lemma_initial_abstraction`
  - Inductive step: use `lemma_refinement_invariant_preserved`

______________________________________________________________________

## Verification Strategy

### Proof Engineering Principles

1. ✅ **Admit Early, Prove Later**: Used `assume` scaffolding
1. ✅ **Bottom-Up Lemmas**: Proved helpers before main theorems
1. ✅ **Triggers Matter**: Careful `#[trigger]` placement
1. 🔶 **Replace Assumes**: Prioritize core proof body completion
1. ✅ **Axiomatize Wisely**: Document remaining axioms with justification

______________________________________________________________________

## Testing & Validation

### Phase 1 Validation ✅

```bash
verus --crate-type lib mod.rs
# verification results:: 33 verified, 0 errors
```

### Phase 2 Validation 🔶

**Current**:

```bash
verus --crate-type lib mod.rs
# verification results:: 54 verified, 0 errors (structure only)
```

**Target** (after completing proof bodies):

- [ ] `lemma_concurrent_step_simulates_sequential` proven (no assume)
- [ ] `lemma_per_object_properties_lift_to_refinement` proven (no assume)
- [ ] `theorem_deterministic_execution` proven (no assume)

______________________________________________________________________

## Risk Assessment

| Risk | Status | Mitigation |
|------|--------|------------|
| vstd fold_left | ✅ Mitigated | Axiomatized |
| Map/Set automation | ✅ Mitigated | Axiomatized |
| Phase 2 core proofs | ⚠️ **Active** | Proof sketches documented, need completion |
| Abstraction function design | ⚠️ **Active** | May need `choose` replacement |

______________________________________________________________________

## Next Steps

1. **Immediate**: Complete easy proofs (`lemma_initial_abstraction`, `lemma_sequential_step_preserves_well_formed`)
1. **Short-term**: Add `transaction_from_task_execution` connection spec
1. **Medium-term**: Fill `lemma_concurrent_step_simulates_sequential` proof body
1. **Long-term**: Complete lifting lemma with true inductive structure

### Estimated Remaining Effort

- **Easy proofs**: 1-2 days
- **Medium proofs**: 1-2 weeks
- **Core proofs**: 2-4 weeks
- **Total**: 3-6 weeks to complete Phase 2
