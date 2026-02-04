# Engineering Plan: Verified-VDC

**Last Updated**: 2026-02-04\
**Status**: ✅ Phase 1 Complete | ✅ Phase 2 Complete (Proof Bodies Mechanized)\
**Methodology**: Spec-Driven Development

______________________________________________________________________

## Project Goal

Build a formally verified dependency controller for deterministic execution systems, following an incremental refinement approach:

- **Phase 1** ✅ **Complete**: Verify dependency controller component correctness
- **Phase 2** ✅ **Complete**: Refinement proof structure and bodies mechanized

______________________________________________________________________

## Current State Assessment

### Verification Results

```text
verification results:: 85 verified, 0 errors
```

> [!IMPORTANT]
> All proof bodies are mechanized (no `assume` statements in the Rust proofs).

### Phase 2 Proof Status

| Proof | Status | File |
|-------|--------|------|
| `lemma_sequential_step_preserves_well_formed` | ✅ **Proven** | sequential_model.rs |
| `lemma_sequential_execution_version_monotonic` | ✅ **Proven** | sequential_model.rs |
| `lemma_dependency_controller_preserves_monotone` | ✅ **Proven** | next_writer.rs |
| `lemma_concurrent_step_simulates_sequential` | ✅ **Proven** | refinement.rs |
| `lemma_initial_abstraction` | ✅ **Proven** | refinement.rs |
| `lemma_refinement_invariant_preserved` | ✅ **Proven** | refinement.rs |
| `lemma_per_object_properties_lift_to_refinement` | ✅ **Proven** | lifting.rs |
| `theorem_deterministic_execution` | ✅ **Proven** | lifting.rs |

### Module Breakdown

| Module | LOC | Purpose | Status |
|--------|-----|---------|--------|
| `types.rs` | 96 | Abstract types | ✅ Phase 1 |
| `concurrent_map.rs` | 174 | Linearizable map specification | ✅ Phase 1 |
| `get_prior_deps.rs` | ~600 | Core dependency tracking | ✅ Phase 1 |
| `task_ordering.rs` | ~220 | Async task ordering | ✅ Phase 1 |
| `sequential_model.rs` | ~300 | Sequential execution model | ✅ Phase 2 |
| `next_writer.rs` | ~250 | Next-writer abstraction | ✅ Phase 2 |
| `refinement.rs` | ~310 | Forward simulation | ✅ Phase 2 |
| `lifting.rs` | ~270 | Global lifting lemma | ✅ Phase 2 |

______________________________________________________________________

## Phase 1: Foundation ✅ Complete

### Completed Jobs

- ✅ Prove sequence max properties (structural induction)
- ✅ Prove version monotonicity (arithmetic reasoning)
- ✅ Prove sequence construction properties (3 induction proofs)
- ✅ Complete main postcondition (`lemma_get_prior_deps_satisfies_post`)
- ✅ Eliminate remaining axioms and discharge scaffolding

### Phase 1 Axioms

None.

______________________________________________________________________

## Phase 2: Refinement ✅ Complete

### What's Done

- ✅ **Sequential Model** - `Transaction`, `ExecutionState`, `sequential_execution` defined
- ✅ **Next-Writer Abstraction** - `has_capability_for_key`, `next_writer_monotone` defined
- ✅ **Forward Simulation Structure** - `abstraction`, `step_corresponds`, `refinement_invariant` defined
- ✅ **Main Theorem Statement** - `theorem_deterministic_execution` stated correctly

### What's Missing

All Phase 2 proof bodies are complete.

______________________________________________________________________

## Verification Strategy

### Proof Engineering Principles

1. ✅ **Admit Early, Prove Later**: Scaffolding removed after mechanization
1. ✅ **Bottom-Up Lemmas**: Proved helpers before main theorems
1. ✅ **Triggers Matter**: Careful `#[trigger]` placement
1. ✅ **Replace Assumes**: Core proof bodies completed
1. ✅ **Axiomatize Wisely**: No remaining axioms in proof bodies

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
