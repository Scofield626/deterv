# Engineering Plan: Verified-VDC

**Last Updated**: 2026-02-03  
**Status**: Phase 1 - Foundation Building  
**Methodology**: Spec-Driven Development

---

## Project Goal

Build a formally verified dependency controller for deterministic execution systems, following an incremental refinement approach:
- **Phase 1** (Current): Verify dependency controller component correctness
- **Phase 2** (Future): Extend to full refinement proof (deterministic execution ≡ sequential log order)

---

## Current State Assessment

### Codebase Metrics
- **Total Lines**: 912 LOC
- **Proof Functions**: 17 total
- **Admitted Proofs**: 10 (58.8% admitted)
- **Verified Properties**: Version monotonicity, dependency tracking, task ordering

### Module Breakdown

| Module | LOC | Purpose | Completeness |
|--------|-----|---------|--------------|
| `types.rs` | 96 | Abstract types (ObjId, SeqNum, NotifyState) | ✅ Complete |
| `concurrent_map.rs` | 174 | Linearizable map specification | ✅ Complete |
| `get_prior_deps.rs` | 423 | Core dependency tracking logic | ⚠️ 7 admitted proofs |
| `task_ordering.rs` | 209 | Async task ordering state machine | ⚠️ 1 admitted proof |
| `mod.rs` | 15 | Module entry point | ✅ Complete |

### Admitted Proofs Inventory

#### `get_prior_deps.rs` (7 admitted)
1. **`lemma_max_rec_is_upper_bound`** (L70-79)
   - **Claim**: Recursive max ≥ all elements
   - **Reason**: Requires detailed induction on sequence structure
   - **Complexity**: Medium

2. **`lemma_fold_equals_rec`** (L83-88)
   - **Claim**: `fold_left` max equals recursive max
   - **Reason**: Requires vstd axioms about fold equivalence
   - **Complexity**: High (depends on vstd internals)

3. **`lemma_next_version_monotonic`** (L104-116)
   - **Claim**: next_version > all input versions
   - **Reason**: Arithmetic reasoning (≥ to >)
   - **Complexity**: Low (follows from above)

4. **`lemma_version_monotonicity_property`** (L305-315)
   - **Claim**: Global version monotonicity
   - **Reason**: Wrapper around lemma_next_version_monotonic
   - **Complexity**: Low (trivial once #3 proven)

5. **`lemma_build_prior_keys_properties`** (L329-345)
   - **Claim**: Prior keys satisfy version guard
   - **Reason**: Induction on sequence construction
   - **Complexity**: Medium

6. **`lemma_build_next_keys_properties`** (L348-361)
   - **Claim**: Next keys match object versions
   - **Reason**: Induction on sequence construction
   - **Complexity**: Medium

7. **`lemma_apply_next_updates_properties`** (L364-376)
   - **Claim**: Map updates preserve all next keys
   - **Reason**: Induction on map updates
   - **Complexity**: Medium

8. **`lemma_get_prior_deps_satisfies_post`** (L379-420) - Partial
   - **Claim**: Main postcondition holds
   - **Reason**: Property 4 connection (L417)
   - **Complexity**: Low (follows from helpers)

#### `task_ordering.rs` (1 admitted)
9. **`lemma_complete_and_notify_preserves_ordering`** (L160-178)
   - **Claim**: Completion preserves ordering invariant
   - **Reason**: Map/Set proof automation
   - **Complexity**: Medium

---

## Phase 1: Foundation (Current Focus)

### Objectives
1. ✅ Establish specification framework
2. ✅ Define core abstractions (types, concurrent map)
3. ✅ Specify dependency tracking postconditions
4. 🔄 **Complete admitted proofs** ← Current bottleneck
5. ⬜ Strengthen interface contracts

### Unfinished Engineering Jobs

#### Priority 1: Critical Path Proofs
These proofs block Phase 2 and must be completed first.

**Job 1.1: Prove Sequence Max Properties**
- **Files**: `get_prior_deps.rs`
- **Proofs**: 
  - `lemma_max_rec_is_upper_bound` (L70)
  - `lemma_fold_equals_rec` (L83)
- **Approach**:
  - Use Verus induction tactics on `Seq` structure
  - May require vstd lemmas about `fold_left`
  - Fallback: Axiomatize fold_left behavior if vstd insufficient
- **Estimated Effort**: 2-3 days
- **Blocker**: Blocks `lemma_next_version_monotonic`

**Job 1.2: Prove Version Monotonicity**
- **Files**: `get_prior_deps.rs`
- **Proofs**: 
  - `lemma_next_version_monotonic` (L104)
  - `lemma_version_monotonicity_property` (L305)
- **Approach**:
  - Arithmetic reasoning: `max + 1 > max ≥ x` implies `max + 1 > x`
  - Should be straightforward once Job 1.1 complete
- **Estimated Effort**: 1 day
- **Blocker**: Depends on Job 1.1

**Job 1.3: Prove Sequence Construction Properties**
- **Files**: `get_prior_deps.rs`
- **Proofs**:
  - `lemma_build_prior_keys_properties` (L329)
  - `lemma_build_next_keys_properties` (L348)
  - `lemma_apply_next_updates_properties` (L364)
- **Approach**:
  - Standard structural induction on sequences
  - Pattern: Base case (empty seq) + inductive step (cons)
- **Estimated Effort**: 2-3 days
- **Blocker**: None (independent)

**Job 1.4: Complete Main Postcondition**
- **Files**: `get_prior_deps.rs`
- **Proofs**: `lemma_get_prior_deps_satisfies_post` (L379)
- **Approach**:
  - Connect helper lemmas to postcondition Property 4
  - Should be mechanical once Jobs 1.2-1.3 complete
- **Estimated Effort**: 1 day
- **Blocker**: Depends on Jobs 1.2, 1.3

#### Priority 2: Task Ordering Proof
**Job 2.1: Prove Ordering Preservation**
- **Files**: `task_ordering.rs`
- **Proofs**: `lemma_complete_and_notify_preserves_ordering` (L160)
- **Approach**:
  - Reason about Map `union_prefer_right` operation
  - Show that adding task to `completed_tasks` preserves invariant
  - May need vstd Map lemmas
- **Estimated Effort**: 2 days
- **Blocker**: None (independent)

#### Priority 3: Interface Strengthening
**Job 3.1: Add Monotone Next-Writer Property**
- **Files**: New file `next_writer.rs` or extend `get_prior_deps.rs`
- **Purpose**: Bridge to refinement framework
- **Specification**:
  ```rust
  /// Property: Version assignment induces monotone next-writer per object
  pub open spec fn monotone_next_writer_property(
      old_map: Map<ObjKey, TaskId>,
      new_map: Map<ObjKey, TaskId>,
      obj_id: ObjId,
      next_version: SeqNum
  ) -> bool {
      // If obj_id has version v in old_map, then next_version > v
      forall|v: SeqNum| old_map.contains_key((obj_id, v)) ==>
          next_version.gt(v)
  }
  
  pub proof fn lemma_get_prior_deps_monotone_next_writer(...)
      ensures monotone_next_writer_property(...)
  ```
- **Estimated Effort**: 1-2 days
- **Blocker**: Depends on Job 1.4

**Job 3.2: Document Integration Contracts**
- **Files**: New `docs/integration_contract.md`
- **Purpose**: Specify assumptions for embedding in larger system
- **Content**:
  - Preconditions for `get_prior_dependency_and_update`
  - Linearizability assumptions on DashMap
  - Async runtime assumptions (Tokio)
  - Ownership/lifetime requirements
- **Estimated Effort**: 1 day
- **Blocker**: None

---

## Phase 2: Refinement (Future Work)

### Objectives
1. Define sequential reference model (log execution semantics)
2. Define abstract state with next-writer metadata
3. Prove forward simulation for each commit
4. Prove global lifting lemma
5. Connect VersionedDependencyController to next-writer capability abstraction

### Prerequisites from Phase 1
- ✅ All admitted proofs completed
- ✅ Monotone next-writer property proven
- ✅ Integration contracts documented

### Estimated Scope
- **New Files**: 3-4 (refinement.rs, sequential_model.rs, lifting.rs)
- **New LOC**: ~800-1000
- **New Proofs**: ~15-20
- **Timeline**: 4-6 weeks

---

## Verification Strategy

### Spec-Driven Development Workflow

```mermaid
graph TD
    A[Write Specification] --> B[State Properties]
    B --> C[Write Proof Skeleton]
    C --> D[Identify Lemmas]
    D --> E[Prove Lemmas]
    E --> F{Verus Verifies?}
    F -->|No| G[Debug/Refine]
    G --> E
    F -->|Yes| H[Document]
    H --> I{More Properties?}
    I -->|Yes| A
    I -->|No| J[Complete]
```

### Proof Engineering Principles
1. **Admit Early, Prove Later**: Use `assume` to scaffold proofs, then fill in
2. **Bottom-Up Lemmas**: Prove small helper lemmas before main theorems
3. **Triggers Matter**: Carefully place `#[trigger]` annotations for quantifiers
4. **Induction Templates**: Reuse structural induction patterns across proofs
5. **Verus Feedback Loop**: Run `verus` frequently to catch errors early

---

## Testing & Validation

### Phase 1 Validation
**Goal**: Ensure all admitted proofs are completed

**Test Command**:
```bash
cd /home/ubuntu/verified-vdc
verus --crate-type lib mod.rs
```

**Success Criteria**:
- ✅ `verification results:: X verified, 0 errors` (X ≥ 31)
- ✅ Zero `assume(...)` statements in proof functions
- ✅ All lemmas have complete proof bodies

**Current Status**: `31 verified, 0 errors` (but with 10 admitted proofs)

### Phase 2 Validation
**Goal**: Refinement proof holds

**Test Command**: Same as Phase 1

**Success Criteria**:
- ✅ Forward simulation lemma verified
- ✅ Global lifting lemma verified
- ✅ Refinement theorem verified

---

## Risk Assessment

| Risk | Likelihood | Impact | Mitigation |
|------|-----------|--------|------------|
| vstd `fold_left` axioms insufficient | Medium | High | Axiomatize or use recursive definition |
| Map/Set automation weak | Medium | Medium | Manual proof steps, use vstd lemmas |
| Induction tactics fail | Low | Medium | Restructure definitions for easier induction |
| Phase 2 scope creep | High | High | Strict phase boundary, defer non-critical features |

---

## Timeline Estimate

### Phase 1 Completion
- **Job 1.1-1.2**: 3-4 days (sequence max + monotonicity)
- **Job 1.3**: 2-3 days (sequence construction)
- **Job 1.4**: 1 day (main postcondition)
- **Job 2.1**: 2 days (task ordering)
- **Job 3.1-3.2**: 2-3 days (interface strengthening)
- **Buffer**: 2 days (debugging, documentation)

**Total**: ~2-3 weeks

### Phase 2 (Future)
**Total**: 4-6 weeks (after Phase 1 complete)

---

## Success Metrics

### Phase 1
- [ ] Zero admitted proofs in codebase
- [ ] Verus verification passes with 0 errors
- [ ] Monotone next-writer property proven
- [ ] Integration contracts documented

### Phase 2
- [ ] Refinement theorem proven
- [ ] Global lifting lemma proven
- [ ] End-to-end determinism guarantee established

---

## Next Steps

1. **Immediate**: Start Job 1.1 (sequence max properties)
2. **This Week**: Complete Jobs 1.1-1.2 (critical path)
3. **Next Week**: Complete Jobs 1.3-1.4 (sequence construction)
4. **Week 3**: Complete Jobs 2.1, 3.1-3.2 (task ordering + interface)
5. **Week 4**: Buffer + documentation + Phase 2 planning
