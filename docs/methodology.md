# Specification-Driven Development Methodology

**Project**: Verified-VDC\
**Methodology**: Spec-First Verification\
**Last Updated**: 2026-02-04

______________________________________________________________________

## 1. Overview

This document defines the development methodology for the Verified-VDC project, following a **specification-driven approach** where formal specifications guide implementation and verification.

______________________________________________________________________

## 2. Core Principles

### 2.1 Specification Before Implementation

```text
Specification → Properties → Proofs → Implementation
```

**NOT**:

```text
Implementation → Tests → Hope it's correct ❌
```

### 2.2 Admit Early, Prove Later

- Use `assume(...)` to scaffold complex proofs
- Focus on getting the specification right first
- Fill in admitted proofs systematically

### 2.3 Incremental Verification

- Verify small components before composing
- Build proof dependency graph bottom-up
- Test each lemma independently

______________________________________________________________________

## 3. Development Workflow

### Phase 1: Specification

**Goal**: Define what correctness means

**Steps**:

1. **Identify the component** to verify
1. **Write abstract types** (e.g., `ObjId`, `SeqNum`)
1. **Define state representation** (e.g., `DependencyControllerSpec`)
1. **Specify operations** using `open spec fn`
1. **State invariants** as `open spec fn` predicates
1. **Write postconditions** for key operations

**Example**:

```rust
// Step 3: State
pub struct DependencyControllerSpec {
    obj_task_map: ConcurrentMapSpec,
    initial_version: SeqNum,
}

// Step 4: Operation
pub open spec fn get_prior_dependency_and_update_spec(...) -> (...)

// Step 5: Invariant
pub open spec fn version_monotonicity_invariant(self) -> bool {
    forall|obj_id| self.next_version_for(obj_id) > self.current_version(obj_id)
}

// Step 6: Postcondition
pub open spec fn get_prior_deps_post(...) -> bool {
    // Properties 1-5
}
```

**Deliverable**: Specification file with `spec` functions (no proofs yet)

______________________________________________________________________

### Phase 2: Property Identification

**Goal**: State what needs to be proven

**Steps**:

1. **List key properties** (safety, liveness, monotonicity, etc.)
1. **Write property statements** as `ensures` clauses
1. **Identify dependencies** between properties
1. **Create proof skeleton** with `assume(...)`

**Example**:

```rust
/// Property: next_version is monotonic
pub proof fn lemma_next_version_monotonic(versions: Seq<(ObjId, SeqNum)>)
    requires versions.len() > 0
    ensures forall|i: int| 0 <= i < versions.len() ==>
        next_version_spec(versions).value > versions[i].1.value
{
    // TODO: Prove this
    assume(forall|i: int| 0 <= i < versions.len() ==>
        next_version_spec(versions).value > versions[i].1.value);
}
```

**Deliverable**: Proof skeletons with admitted proofs

______________________________________________________________________

### Phase 3: Proof Engineering

**Goal**: Replace `assume` with actual proofs

**Steps**:

1. **Identify helper lemmas** needed
1. **Prove helpers bottom-up** (leaves first)
1. **Use helpers in main proofs**
1. **Run Verus frequently** to catch errors early
1. **Iterate on triggers** for quantifiers

**Example**:

```rust
// Helper lemma
pub proof fn lemma_max_is_upper_bound(versions: Seq<(ObjId, SeqNum)>)
    requires versions.len() > 0
    ensures forall|i: int| 0 <= i < versions.len() ==>
        max_seq_num(versions).value >= versions[i].1.value
{
    // Structural induction on versions
    if versions.len() == 1 {
        // Base case: trivial
    } else {
        // Inductive case
        lemma_max_is_upper_bound(versions.drop_first());
        // ... inductive reasoning
    }
}

// Main proof using helper
pub proof fn lemma_next_version_monotonic(versions: Seq<(ObjId, SeqNum)>)
    requires versions.len() > 0
    ensures forall|i: int| 0 <= i < versions.len() ==>
        next_version_spec(versions).value > versions[i].1.value
{
    lemma_max_is_upper_bound(versions);  // Use helper
    // max + 1 > max >= any element, so max + 1 > any element
}
```

**Deliverable**: Fully proven lemmas (no `assume`)

______________________________________________________________________

### Phase 4: Verification

**Goal**: Ensure Verus accepts all proofs

**Steps**:

1. **Run Verus**: `verus --crate-type lib mod.rs`
1. **Check for errors**: Fix any verification failures
1. **Audit `assume` statements**: Ensure none remain in critical paths
1. **Document admitted proofs**: If any remain, document why

**Success Criteria**:

```text
verification results:: X verified, 0 errors
```

**Deliverable**: Verified codebase

______________________________________________________________________

### Phase 5: Documentation

**Goal**: Make verification accessible to others

**Steps**:

1. **Update README**: Reflect current verification status
1. **Document invariants**: Explain what properties hold
1. **Write integration guide**: How to use verified component
1. **Create proof guide**: Explain proof structure for maintainers

**Deliverable**: Comprehensive documentation

______________________________________________________________________

## 4. Proof Engineering Techniques

### 4.1 Structural Induction on Sequences

**Pattern**:

```rust
pub proof fn lemma_sequence_property(seq: Seq<T>)
    requires seq.len() > 0
    ensures property(seq)
    decreases seq.len()
{
    if seq.len() == 1 {
        // Base case: prove property(seq) for single element
    } else {
        // Inductive hypothesis: property holds for seq.drop_first()
        lemma_sequence_property(seq.drop_first());

        // Inductive step: show property(seq) using IH
        // ...
    }
}
```

**Use Cases**:

- `build_prior_keys_properties`
- `build_next_keys_properties`
- `apply_next_updates_properties`

______________________________________________________________________

### 4.2 Quantifier Triggers

**Problem**: Verus needs hints to instantiate quantifiers

**Solution**: Use `#[trigger]` annotations

**Example**:

```rust
// Bad: Verus may not know when to instantiate
ensures forall|i: int| 0 <= i < seq.len() ==> seq[i] > 0

// Good: Trigger on seq[i]
ensures forall|i: int| 0 <= i < seq.len() ==> #[trigger] seq[i] > 0
```

**Guidelines**:

- Trigger on expressions that appear in the proof context
- Avoid triggers on constants or simple variables
- Use multiple triggers if needed: `#[trigger] expr1, #[trigger] expr2`

______________________________________________________________________

### 4.3 Proof by Cases

**Pattern**:

```rust
pub proof fn lemma_property(x: T)
    ensures property(x)
{
    if condition(x) {
        // Case 1: prove property(x) assuming condition(x)
    } else {
        // Case 2: prove property(x) assuming !condition(x)
    }
}
```

**Use Cases**:

- `entry_or_insert` (key exists vs. doesn't exist)
- `ignore_prior` / `ignore_next` flags

______________________________________________________________________

### 4.4 Lemma Composition

**Pattern**:

```rust
pub proof fn lemma_main_property(...)
    ensures main_property(...)
{
    lemma_helper1(...);  // Proves sub-property 1
    lemma_helper2(...);  // Proves sub-property 2
    // Combine helpers to prove main_property
}
```

**Use Cases**:

- `lemma_get_prior_deps_satisfies_post` uses multiple helper lemmas

______________________________________________________________________

### 4.5 Set Comprehension for SMT Automation

**Pattern**: Prefer `Set::new` with an existential witness when defining sets derived
from map domains or filtered collections. This makes membership conditions explicit
and often improves SMT automation.

**Example**:

```rust
pub open spec fn committed_versions_for_object(
    next_writer_map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    obj_id: ObjId,
) -> Set<SeqNum> {
    Set::new(|ver: SeqNum|
        exists|key: ObjKey|
            next_writer_map.dom().contains(key)
            && key.0 == obj_id
            && completed_tasks.contains(next_writer_map[key])
            && key.1 == ver)
}
```

______________________________________________________________________

## 5. Common Pitfalls & Solutions

### 5.1 Verus Can't Prove Obvious Arithmetic

**Problem**:

```rust
ensures x + 1 > x  // Verus may fail
```

**Solution**: Use explicit arithmetic lemmas or `recommends` clauses

```rust
pub open spec fn next_spec(self) -> SeqNum
    recommends self.value < u64::MAX
{
    SeqNum { value: (self.value + 1) as u64 }
}
```

______________________________________________________________________

### 5.2 Quantifier Instantiation Failures

**Problem**: Verus doesn't know when to apply `forall` statements

**Solution**: Add triggers or call helper lemmas explicitly

```rust
// Instead of relying on automatic instantiation
assert(forall|i| property(i));

// Explicitly instantiate for specific i
assert(property(5));  // Verus can use forall to prove this
```

______________________________________________________________________

### 5.3 Recursive Function Termination

**Problem**: Verus requires proof of termination

**Solution**: Add `decreases` clause

```rust
pub open spec fn recursive_fn(seq: Seq<T>) -> U
    decreases seq.len()  // Show this decreases each call
{
    if seq.len() == 0 { base_case }
    else { recursive_fn(seq.drop_first()) }  // seq.len() decreases
}
```

______________________________________________________________________

## 6. Verification Checklist

### Before Committing Code

- [ ] All new `spec` functions have documentation
- [ ] All new `proof` functions have clear `requires`/`ensures`
- [ ] Verus verification passes: `verus --crate-type lib mod.rs`
- [ ] No new `assume(...)` without justification comment
- [ ] Triggers added to quantifiers where needed
- [ ] Proof complexity documented (if > 20 LOC)

### Before Merging to Main

- [ ] All critical path proofs completed (no `assume`)
- [ ] Integration tests pass (if applicable)
- [ ] Documentation updated (README, design doc)
- [ ] Proof dependency graph updated (if structure changed)

______________________________________________________________________

## 7. Tools & Commands

### 7.1 Verus Verification

**Basic**:

```bash
verus --crate-type lib mod.rs
```

**Verbose** (show proof details):

```bash
verus --crate-type lib mod.rs --verbose
```

**Single File**:

```bash
verus --crate-type lib types.rs
```

### 7.2 Proof Metrics

**Count admitted proofs**:

```bash
grep -r "assume(" . --include="*.rs" | wc -l
```

**Count proof functions**:

```bash
grep -r "pub proof fn" . --include="*.rs" | wc -l
```

**Lines of code**:

```bash
find . -name "*.rs" -exec wc -l {} + | tail -1
```

### 7.3 Proof Debugging

**Isolate failing proof**:

1. Comment out other proofs
1. Run Verus on single file
1. Add `assert(...)` statements to narrow down issue

**Check SMT solver output**:

```bash
verus --crate-type lib mod.rs --log-all
```

______________________________________________________________________

## 8. Example: Adding a New Property

**Scenario**: Prove that `build_next_keys` preserves object IDs

### Step 1: Write Specification

```rust
pub open spec fn build_next_keys_preserves_obj_ids(
    obj_versions: Seq<(ObjId, SeqNum)>,
    next_version: SeqNum,
) -> bool {
    let next_keys = DependencyControllerSpec::build_next_keys(obj_versions, next_version);
    forall|i: int| 0 <= i < obj_versions.len() ==>
        next_keys[i].0 == obj_versions[i].0
}
```

### Step 2: Write Proof Skeleton

```rust
pub proof fn lemma_build_next_keys_preserves_obj_ids(
    obj_versions: Seq<(ObjId, SeqNum)>,
    next_version: SeqNum,
)
    ensures build_next_keys_preserves_obj_ids(obj_versions, next_version)
{
    // TODO: Prove by induction
    assume(build_next_keys_preserves_obj_ids(obj_versions, next_version));
}
```

### Step 3: Prove by Induction

```rust
pub proof fn lemma_build_next_keys_preserves_obj_ids(
    obj_versions: Seq<(ObjId, SeqNum)>,
    next_version: SeqNum,
)
    ensures build_next_keys_preserves_obj_ids(obj_versions, next_version)
    decreases obj_versions.len()
{
    if obj_versions.len() == 0 {
        // Base case: empty sequence, trivially true
    } else {
        // Inductive hypothesis
        lemma_build_next_keys_preserves_obj_ids(obj_versions.drop_first(), next_version);

        // Inductive step: show property holds for full sequence
        let next_keys = DependencyControllerSpec::build_next_keys(obj_versions, next_version);
        assert(next_keys[0].0 == obj_versions[0].0);  // First element
        // IH gives us the rest
    }
}
```

### Step 4: Verify

```bash
verus --crate-type lib get_prior_deps.rs
```

### Step 5: Document

Add to README:

```markdown
- ✅ `build_next_keys` preserves object IDs
```

______________________________________________________________________

## 9. Phase-Specific Guidelines

### Phase 1: Foundation Building

**Focus**: Get specifications right, admit proofs liberally

**Guidelines**:

- Prioritize specification clarity over proof completeness
- Use `assume` to scaffold complex proofs
- Document all admitted proofs with reason
- Run Verus frequently to catch spec errors

**Deliverable**: Complete specification with admitted proofs

______________________________________________________________________

### Phase 2: Proof Completion

**Focus**: Replace `assume` with real proofs

**Guidelines**:

- Work bottom-up (helper lemmas first)
- Test each lemma independently
- Use induction templates for sequences/maps
- Add triggers to quantifiers

**Deliverable**: Fully verified component (0 admitted proofs)

______________________________________________________________________

### Phase 3: Final-State Refinement

**Focus**: Prove final‑state equivalence to the sequential model

**Guidelines**:

- Define sequential reference model first
- Define an abstraction from concurrent state to sequential state
- Prove per‑object invariants and a global lifting lemma
- Prove a full‑execution completion condition (all tasks in the log complete)
- Treat step‑wise simulation and linearization points as optional extensions

**Deliverable**: End‑to‑end final‑state determinism proof

______________________________________________________________________

## 10. Success Metrics

### Phase 1

- [ ] Specification complete (all operations defined)
- [ ] Postconditions stated (all key properties)
- [ ] Verus accepts specifications (0 spec errors)
- [ ] Admitted proofs documented (reason + complexity)

### Phase 2

- [ ] All admitted proofs completed (0 `assume`)
- [ ] Verus verification passes (0 errors)
- [ ] Proof dependency graph documented
- [ ] Integration contracts written

### Phase 3

- [ ] Sequential model defined
- [ ] Abstraction function defined
- [ ] Per‑object invariants + lifting lemma proven
- [ ] Final‑state determinism theorem proven
- [ ] (Optional) Step‑wise simulation documented as future work

______________________________________________________________________

## 11. References

- **Verus Tutorial**: <https://verus-lang.github.io/verus/guide/>
- **vstd Documentation**: <https://verus-lang.github.io/verus/verusdoc/vstd/>
- **Proof Patterns**: See `docs/proof_patterns.md` (TODO)
