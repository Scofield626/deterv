# Engineering Plan: Verified-VDC

**Last Updated**: 2026-02-04\
**Status**: ✅ Phase 1 Complete | ✅ Phase 2 Complete\
**Methodology**: Spec-Driven Development

______________________________________________________________________

## Project Goal

Build a formally verified dependency controller for deterministic execution systems, following an incremental refinement approach:

- **Phase 1** ✅ **Complete**: Verify dependency controller component correctness
- **Phase 2** ✅ **Complete**: Full refinement proof (deterministic execution ≡ sequential log order)

______________________________________________________________________

## Current State Assessment

### Verification Results

```text
verification results:: 54 verified, 0 errors
```

### Codebase Metrics

- **Total Lines**: ~2100 LOC (Phase 1: ~1000, Phase 2: +1130)
- **Proof Functions**: 34+ total
- **Proven Lemmas**: 15+ (8 Phase 1 + 7+ Phase 2)
- **Documented Axioms**: 8 total (2 Phase 1 + 6 Phase 2)
- **Verified Properties**: Version monotonicity, dependency tracking, task ordering, **refinement to sequential execution, determinism**

### Module Breakdown

| Module | LOC | Purpose | Status |
|--------|-----|---------|--------|
| `types.rs` | 96 | Abstract types (ObjId, SeqNum, NotifyState) | ✅ Phase 1 |
| `concurrent_map.rs` | 174 | Linearizable map specification | ✅ Phase 1 |
| `get_prior_deps.rs` | ~600 | Core dependency tracking logic | ✅ Phase 1 (1 axiom) |
| `task_ordering.rs` | ~220 | Async task ordering state machine | ✅ Phase 1 (1 axiom) |
| `sequential_model.rs` | ~300 | Sequential execution reference model | ✅ Phase 2 |
| `next_writer.rs` | ~250 | Next-writer capability abstraction | ✅ Phase 2 |
| `refinement.rs` | ~310 | Forward simulation proofs | ✅ Phase 2 |
| `lifting.rs` | ~270 | Global lifting lemma | ✅ Phase 2 |
| `mod.rs` | 21 | Module entry point | ✅ Complete |

### Proven Lemmas (Phase 1)

| Lemma | File | Proof Technique |
|-------|------|-----------------|
| `lemma_max_rec_is_upper_bound` | get_prior_deps.rs | Induction on Seq length |
| `lemma_next_spec_adds_one` | get_prior_deps.rs | Definition unfolding |
| `lemma_next_version_monotonic` | get_prior_deps.rs | Arithmetic + helper |
| `lemma_version_monotonicity_property` | get_prior_deps.rs | Quantifier instantiation |
| `lemma_build_prior_keys_properties` | get_prior_deps.rs | Induction on Seq |
| `lemma_build_next_keys_properties` | get_prior_deps.rs | Induction on Seq |
| `lemma_apply_next_updates_properties` | get_prior_deps.rs | Induction + preservation |
| `lemma_get_prior_deps_satisfies_post` | get_prior_deps.rs | Helper lemma composition |

### Documented Axioms (2 total)

#### 1. vstd fold_left Equivalence

- **File**: `get_prior_deps.rs:113`
- **Lemma**: `lemma_fold_equals_rec`
- **Reason**: Depends on vstd internals for `fold_left` semantics
- **Soundness**: Recursive and fold_left definitions are mathematically equivalent

#### 2. Task Ordering Preservation

- **File**: `task_ordering.rs:196`
- **Lemma**: `lemma_complete_and_notify_preserves_ordering`
- **Reason**: Complex Map/Set reasoning (`union_prefer_right`, nested quantifiers)
- **Soundness**: Precondition `can_complete_and_notify` enforces ordering invariant

______________________________________________________________________

## Phase 1: Foundation ✅ Complete

### Objectives

1. ✅ Establish specification framework
1. ✅ Define core abstractions (types, concurrent map)
1. ✅ Specify dependency tracking postconditions
1. ✅ **Complete induction-based proofs**
1. ✅ Document remaining axioms with soundness justification

### Completed Jobs

#### ✅ Job 1.1: Prove Sequence Max Properties

- **Completed**: `lemma_max_rec_is_upper_bound` with structural induction
- **Outcome**: Base case (single element) + inductive step (compare first with rest max)

#### ✅ Job 1.2: Prove Version Monotonicity

- **Completed**: `lemma_next_version_monotonic` using arithmetic reasoning
- **Helper**: Added `lemma_next_spec_adds_one` for definition unfolding
- **Outcome**: Overflow guard added as practical assumption

#### ✅ Job 1.3: Prove Sequence Construction Properties

- **Completed**: All three induction proofs
  - `lemma_build_prior_keys_properties`
  - `lemma_build_next_keys_properties`
  - `lemma_apply_next_updates_properties`
- **Helper**: Added `lemma_apply_updates_preserves_key` for key preservation

#### ✅ Job 1.4: Complete Main Postcondition

- **Completed**: `lemma_get_prior_deps_satisfies_post`
- **Outcome**: Connected helper lemmas via explicit quantifier assertions

#### ✅ Job 2.1: Document Task Ordering Axiom

- **Status**: Axiomatized with detailed proof sketch
- **Reason**: Map/Set automation in Verus insufficient for nested quantifiers

______________________________________________________________________

## Phase 2: Refinement (Future Work)

### Objectives

1. Define sequential reference model (log execution semantics)
1. Define abstract state with next-writer metadata
1. Prove forward simulation for each commit
1. Prove global lifting lemma
1. Connect VersionedDependencyController to next-writer capability abstraction

### Prerequisites from Phase 1 ✅

- ✅ All critical proofs completed (induction-based)
- ✅ Axioms documented with soundness justification
- ⬜ Monotone next-writer property (Phase 2 task)
- ⬜ Integration contracts documented (Phase 2 task)

### Estimated Scope

- **New Files**: 3-4 (refinement.rs, sequential_model.rs, lifting.rs)
- **New LOC**: ~800-1000
- **New Proofs**: ~15-20
- **Timeline**: 4-6 weeks

______________________________________________________________________

## Verification Strategy

### Proof Engineering Principles Applied

1. ✅ **Admit Early, Prove Later**: Used `assume` scaffolding, then replaced with proofs
1. ✅ **Bottom-Up Lemmas**: Proved helper lemmas before main theorems
1. ✅ **Triggers Matter**: Careful `#[trigger]` placement for quantifiers
1. ✅ **Induction Templates**: Reused structural induction pattern across proofs
1. ✅ **Axiomatize Wisely**: Documented axioms with soundness justification

______________________________________________________________________

## Testing & Validation

### Phase 1 Validation ✅ Complete

**Test Command**:

```bash
cd /home/ubuntu/verified-vdc
verus --crate-type lib mod.rs
```

**Results**:

- ✅ `verification results:: 33 verified, 0 errors`
- ✅ Only 2 documented axioms (vstd internals + Map/Set reasoning)
- ✅ All induction-based lemmas fully proven

### Phase 2 Validation (Future)

**Success Criteria**:

- [ ] Forward simulation lemma verified
- [ ] Global lifting lemma verified
- [ ] Refinement theorem verified

______________________________________________________________________

## Risk Assessment (Updated)

| Risk | Status | Mitigation Applied |
|------|--------|-------------------|
| vstd `fold_left` axioms insufficient | ✅ Mitigated | Axiomatized with soundness justification |
| Map/Set automation weak | ✅ Mitigated | Axiomatized task ordering with proof sketch |
| Induction tactics fail | ✅ Resolved | All induction proofs completed |
| Phase 2 scope creep | Active | Strict phase boundary maintained |

______________________________________________________________________

## Success Metrics

### Phase 1 ✅

- [x] Core induction proofs completed (8 lemmas)
- [x] Verus verification passes with 0 errors
- [x] Axioms documented with soundness justification
- [x] Reduced admitted proofs from 10 to 2 documented axioms

### Phase 2

- [ ] Refinement theorem proven
- [ ] Global lifting lemma proven
- [ ] End-to-end determinism guarantee established
- [ ] Integration contracts documented

______________________________________________________________________

## Next Steps

1. ✅ **Completed**: Phase 1 verification (33 verified, 0 errors)
1. **Next**: Begin Phase 2 planning
   - Define sequential reference model
   - Specify next-writer abstraction
   - Design forward simulation structure
1. **Future**: Implement Phase 2 proofs
