# Design Document: Verified Dependency Controller

**Version**: 1.4
**Date**: 2026-02-06\
**Status**: ✅ Phase 1 + Phase 2 Complete | VerusSync Phase B + Phase C + Phase D Complete | 105 verified, 0 errors

______________________________________________________________________

## 1. Overview

### 1.1 Purpose

The Versioned Dependency Controller (VDC) is a formally verified component for managing task dependencies in concurrent deterministic execution systems. It ensures that tasks execute in dependency order while exploiting parallelism.

### 1.2 Design Philosophy

- **Correctness First**: Formal verification over performance optimization
- **Modular Reasoning**: Per-object local properties compose to global guarantees
- **Incremental Refinement**: Build foundation first, then extend to full refinement (completed)

### 1.3 Verification Approach

We follow **Option C: Hybrid (Incremental Refinement)** from the comparison analysis:

- **Phase 1**: Verify dependency controller component correctness (complete)
- **Phase 2**: Full refinement proof (execution ≡ sequential log order) (complete)
- **VerusSync Track (Phase B + C + D complete)**: Transition-backed wrappers, concrete harnesses, and refinement-bridge theorem reuse for executable migration

______________________________________________________________________

## 2. System Architecture

### 2.1 Component Diagram

```mermaid
graph TB
    subgraph "Verified Specification Layer"
        A[DependencyControllerSpec]
        B[ConcurrentMapSpec]
        C[TaskState]
    end

    subgraph "Core Abstractions"
        D[ObjId]
        E[SeqNum]
        F[ObjKey = ObjId × SeqNum]
        G[NotifyState]
    end

    subgraph "Key Operations"
        H[get_prior_dependency_and_update]
        I[next_version_spec]
        J[build_prior_keys]
        K[build_next_keys]
    end

    A --> B
    A --> H
    H --> I
    H --> J
    H --> K
    B --> F
    C --> G
    D --> F
    E --> F
```

### 2.2 Abstraction Layers

| Layer | Purpose | Files |
|-------|---------|-------|
| **Abstract Types** | Model external types (ObjectID, SequenceNumber) | `types.rs` |
| **Concurrent Map** | Linearizable map specification | `concurrent_map.rs` |
| **Dependency Logic** | Version calculation & key construction | `get_prior_deps.rs` |
| **Task Ordering** | Async coordination state machine | `task_ordering.rs` |

______________________________________________________________________

## 3. Core Abstractions

### 3.1 Object Versioning Model

**Key Insight**: Each object is identified by `(ObjId, SeqNum)` pairs, where `SeqNum` represents the version.

```rust
pub type ObjKey = (ObjId, SeqNum)

// Example:
// Object "account_123" at version 5 → (ObjId{id: 123}, SeqNum{value: 5})
```

**Version Monotonicity Invariant**:

```text
∀ versions: Seq<(ObjId, SeqNum)>.
    next_version(versions) > max(versions)
```

### 3.2 Dependency Controller State

```rust
pub struct DependencyControllerSpec {
    obj_task_map: ConcurrentMapSpec,  // (ObjId, SeqNum) → TaskId
    initial_version: SeqNum,          // Fixed at 2
}
```

**State Invariants**:

1. **Entry Immutability**: Once `(obj, ver) → task` is inserted, it never changes
1. **Version Gaps**: Versions may have gaps (not all versions exist)
1. **Monotone Assignment**: New versions are always > existing versions

### 3.3 Task Ordering State Machine

```rust
pub struct TaskState {
    notify_states: Map<ObjKey, NotifyState>,      // Pending | Signaled
    completed_tasks: Set<TaskId>,
    task_predecessors: Map<TaskId, Set<ObjKey>>,  // Dependencies
}
```

**Ordering Invariant**:

```text
∀ task ∈ completed_tasks.
    ∀ prior_key ∈ task_predecessors[task].
        notify_states[prior_key] == Signaled
```

**Meaning**: A task can only complete after all its dependencies are signaled.

### 3.4 Committed Versions Set (Refinement)

For refinement proofs, we compute the set of committed versions for a given object by
scanning the next-writer map for keys whose tasks are completed. The definition is
written as a set comprehension to preserve set semantics and improve SMT automation.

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

## 4. Core Algorithm: get_prior_dependency_and_update

### 4.1 High-Level Flow

```mermaid
sequenceDiagram
    participant Task
    participant VDC as DependencyController
    participant Map as obj_task_map

    Task->>VDC: get_prior_dependency_and_update(obj_versions)
    VDC->>VDC: next_version = max(obj_versions) + 1

    loop For each (obj_id, seq_num) in obj_versions
        VDC->>Map: Check if (obj_id, seq_num) exists
        alt Exists AND seq_num > initial_version
            Map-->>VDC: Return task_id
            VDC->>VDC: Add to prior_keys
        end
    end

    loop For each obj_id in obj_versions
        VDC->>Map: entry_or_insert((obj_id, next_version), task_id)
        VDC->>VDC: Add to next_keys
    end

    VDC-->>Task: (prior_keys, next_keys)
```

### 4.2 Specification

```rust
pub open spec fn get_prior_dependency_and_update_spec(
    self,
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
    ignore_prior: bool,
    ignore_next: bool,
) -> (DependencyControllerSpec, Seq<ObjKey>, Seq<ObjKey>)
```

**Postconditions** (`get_prior_deps_post`):

1. `ignore_prior ⟹ prior_keys.len() == 0`
1. `¬ignore_prior ⟹ ∀ key ∈ prior_keys. old_map.contains_key(key) ∧ key.1 > initial_version`
1. `ignore_next ⟹ next_keys.len() == 0`
1. `¬ignore_next ⟹ ∀ obj ∈ obj_versions. new_map.contains_key((obj.0, next_version))`
1. `¬ignore_next ⟹ next_keys.len() == obj_versions.len()`

### 4.3 Version Calculation

**Algorithm**: Compute `max(versions) + 1` via a recursive max

```rust
pub open spec fn next_version_spec(versions: Seq<(ObjId, SeqNum)>) -> SeqNum {
    max_seq_num(versions).next_spec()  // max + 1
}
```

**Proven Property**:

```text
∀ i ∈ [0, versions.len()).
    next_version_spec(versions).value > versions[i].1.value
```

______________________________________________________________________

## 5. Concurrency Model

### 5.1 Linearizability Assumptions

**ConcurrentMapSpec** models `DashMap` with atomic operations:

- `insert(key, value)`: Linearization point = moment key added
- `get(key)`: Linearization point = moment presence/absence observed
- `entry_or_insert(key, value)`: Linearization point = read existing OR insert new

**Rely-Guarantee Conditions**:

- **Rely**: Other tasks may insert new entries, but existing entries never change
- **Guarantee**: A task only inserts its own `next_version` keys

### 5.2 Async Coordination Pattern

```rust
// Pseudocode mapping to actual implementation
async fn spawn_task(obj_versions: Vec<(ObjId, SeqNum)>) {
    // 1. Get dependencies
    let (prior_keys, next_keys) = 
        dependency_controller.get_prior_dependency_and_update(task_id, obj_versions);

    // 2. Await prior dependencies
    for prior_key in prior_keys {
        let notify = get_notify_handle(prior_key);
        notify.notified().await;  // Block until signaled
    }

    // 3. Execute business logic
    execute_transaction();

    // 4. Signal next tasks
    for next_key in next_keys {
        let notify = get_notify_handle(next_key);
        notify.notify_one();  // Wake one waiter
    }
}
```

**Verified Property**: This pattern preserves the ordering invariant (task_ordering.rs).

______________________________________________________________________

## 6. Proof Architecture

### 6.1 Proof Dependency Graph

```mermaid
graph TD
    A[lemma_max_rec_is_upper_bound] --> B[lemma_fold_equals_rec]
    B --> C[lemma_next_version_monotonic]
    C --> D[lemma_version_monotonicity_property]

    E[lemma_build_prior_keys_properties] --> F[lemma_get_prior_deps_satisfies_post]
    G[lemma_build_next_keys_properties] --> F
    H[lemma_apply_next_updates_properties] --> F
    C --> F

    I[lemma_complete_and_notify_preserves_ordering] --> J[Task Ordering Correctness]

    F --> K[Dependency Tracking Correctness]

    style A fill:#ffcccc
    style B fill:#ffcccc
    style C fill:#ffcccc
    style D fill:#ffcccc
    style E fill:#ffcccc
    style G fill:#ffcccc
    style H fill:#ffcccc
    style I fill:#ffcccc
    style K fill:#ccffcc
    style J fill:#ccffcc
```

**Legend**: 🔴 Red = Helper Lemmas, 🟢 Green = Proven/Target Properties

> **Status**: Phase 1 + Phase 2 proof bodies plus VerusSync Phase B/C bridge lemmas are mechanized (no `assume` statements).
> Uses standard vstd Map/Set axioms for set/map reasoning.

### 6.2 Proof Strategy

**Bottom-Up Approach**:

1. Prove helper lemmas about sequences (recursive max)
1. Prove version monotonicity using helpers
1. Prove sequence construction properties (prior/next keys)
1. Compose helpers into main postcondition
1. Prove task ordering preservation independently

**Induction Patterns**:

- **Sequences**: Structural induction on `Seq` (base: empty, step: cons)
- **Maps**: Induction on map updates (base: empty, step: insert)

______________________________________________________________________

## 7. Phase Scope

### 7.1 Phase 1: Component Verification (Complete)

**What We Prove**:

- ✅ Version monotonicity: `next_version > all inputs`
- ✅ Dependency tracking: Prior keys exist, next keys created
- ✅ Task ordering: Completed tasks have signaled predecessors

**Note**: Phase 1 alone does not establish refinement or determinism; Phase 2 closes this gap.

**Deliverable**: Verified building block with interface contracts

### 7.2 Phase 2: Refinement (Complete)

**What We Prove**:

1. **Sequential Reference Model** (defined in `sequential_model.rs`):

   ```rust
   pub open spec fn sequential_execution(log: Seq<Transaction>) -> ExecutionState
   ```

1. **Next-Writer Capability Abstraction** (defined in `next_writer.rs`):

   ```rust
   pub open spec fn get_next_writer(
       map: Map<ObjKey, TaskId>,
       obj_id: ObjId,
       version: SeqNum,
   ) -> Option<TaskId>
   ```

1. **Final-State Lifting** (in `lifting.rs`):

   ```rust
   pub proof fn lemma_per_object_properties_lift_to_refinement(...)
   ```

**Deliverable**: End-to-end determinism guarantee (concurrent execution ≡ sequential log order)

### 7.3 VerusSync Track: Phase B + Phase C + Phase D (Complete)

**What We Prove**:

- ✅ Transition-backed wrapper proof step for multi-object `get_prior_dependency_and_update`
- ✅ Linearized executable wrapper using `atomic_with_ghost!`
- ✅ Concrete no-precondition harnesses for `(ignore_prior, ignore_next)` settings: `(false, false)`, `(true, false)`, `(false, true)`
- ✅ Overflow-bound helper (`max_seq_num < u64::MAX`) for concrete harness construction
- ✅ Phase C bridge lemmas in `sync/refines_spec.rs` connecting sync transition shapes to `DependencyControllerSpec`/`TaskState` operations
- ✅ Phase C theorem-reuse bridge from sync abstraction to existing Phase 2 lifting/refinement theorem path
- ✅ Phase D interleaving harnesses in `sync/harness.rs` for same-object ordering, overlapping write sets, and independent-object non-interference

**Deliverable**: Verified bridge from dependency spec contracts to executable wrapper linearization points, theorem reuse path, and representative interleaving safety harnesses

______________________________________________________________________

## 8. Design Decisions & Rationales

### 8.1 Why Per-Object Reasoning?

**Alternative**: Global invariants over all transactions × objects

**Chosen Approach**: Per-object local properties

**Rationale**:

- **Scalability**: Proof complexity O(objects) vs O(transactions × objects)
- **Modularity**: Can verify objects independently
- **Composability**: Local properties lift to global via lifting lemma (proved in `lifting.rs`)

### 8.2 Why Specification-Only (No Executable Code)?

**Alternative**: Verify executable Rust code directly

**Chosen Approach**: Pure `spec` functions

**Rationale**:

- **Focus**: Prove algorithm correctness, not implementation details
- **Simplicity**: Avoid reasoning about DashMap internals, Tokio runtime
- **Abstraction**: Model external types without Sui dependencies

**Trade-off**: Must manually ensure implementation matches specification

### 8.3 Why Version Gaps Are Allowed?

**Alternative**: Require consecutive versions (no gaps)

**Chosen Approach**: Allow gaps (versions can be skipped)

**Rationale**:

- **Aborts**: If a transaction aborts, its version is skipped
- **Flexibility**: Simplifies proof (no need to track "used" versions)
- **Correctness**: Monotonicity still holds even with gaps

### 8.4 Why `initial_version = 2`?

**Context**: Matches production code in Sui

**Rationale**:

- Version 0: Reserved for non-existent objects
- Version 1: Reserved for genesis/initial state
- Version 2+: User transactions

**Impact**: Prior key guard is `seq_num > initial_version` (i.e., `> 2`)

______________________________________________________________________

## 9. Integration Contract

### 9.1 Assumptions on External Components

**DashMap Linearizability**:

- `entry` operation is atomic (linearizable)
- No spurious failures (if key exists, `entry` finds it)

**Tokio Notify Semantics**:

- `notify_one()` eventually signals exactly one waiter
- `notified().await` blocks until signaled
- No lost notifications (if signaled before await, await returns immediately)

**Spawn Ordering**:

- Tasks call `get_prior_dependency_and_update` atomically w.r.t. dependency map
- No interleaving between reading prior keys and inserting next keys

### 9.2 Preconditions for Clients

**Calling `get_prior_dependency_and_update`**:

1. `obj_versions.len() > 0` (non-empty input)
1. `max(obj_versions).value < u64::MAX` (no overflow)
1. All `obj_id` values are valid (non-zero, unique within transaction)

**Ownership Requirements**:

- Caller must ensure `task_id` is unique per invocation
- Caller must not reuse `next_keys` for different tasks

### 9.3 Postconditions for Clients

**Guarantees**:

1. `next_version > all input versions` (monotonicity)
1. `prior_keys` reference existing entries with `version > initial_version`
1. `next_keys` are created in the map for all objects
1. If task awaits all `prior_keys` before executing, ordering is preserved

______________________________________________________________________

## 10. Extensions and Future Work

### 10.1 Phase 2 Refinement (Completed)

**Goal**: Prove deterministic execution ≡ sequential log order

**Implemented In**:

- Sequential reference model (`sequential_model.rs`)
- Next-writer capability abstraction (`next_writer.rs`)
- Forward simulation proof (`refinement.rs`)
- Global lifting lemma + determinism theorem (`lifting.rs`)

### 10.2 Potential Enhancements (Exploratory)

**Garbage Collection**:

- Prove that removing old versions preserves correctness
- Requires liveness properties (eventually safe to GC)

**Abort Handling**:

- Model transaction aborts explicitly
- Prove that aborted transactions don't violate monotonicity

**Distributed Extension**:

- Multi-node dependency tracking
- Cross-node version coordination

**Performance Optimization**:

- Lock-free algorithms for hot paths
- Verify optimizations preserve correctness

______________________________________________________________________

## 11. References

### 11.1 Related Work

**Perennial** (Global reasoning for concurrent systems):

- Uses global invariants over all threads
- Our approach: Per-object local reasoning for better scalability

**IronFleet** (Verified distributed systems):

- Proves refinement to state machine specification
- Our refinement proof follows a similar approach

**Verus** (Verification tool):

- Rust-based verification with SMT backend
- Our tool of choice for this project

### 11.2 External Dependencies

- **Verus**: <https://github.com/verus-lang/verus>
- **vstd**: Verus standard library (Seq, Map, Set)
- **DashMap**: <https://github.com/xacrimon/dashmap> (modeled, not verified)
- **Tokio**: <https://tokio.rs> (modeled, not verified)

______________________________________________________________________

## 12. Glossary

| Term | Definition |
|------|------------|
| **ObjId** | Object identifier (abstract u64) |
| **SeqNum** | Sequence number / version (abstract u64) |
| **ObjKey** | Object key = (ObjId, SeqNum) pair |
| **TaskId** | Unique identifier for async task (u64) |
| **NotifyState** | Pending or Signaled (async coordination) |
| **Linearizability** | Concurrent operations appear atomic |
| **Refinement** | Implementation ≈ specification |
| **Forward Simulation** | Each concrete step maps to abstract step |
| **Lifting Lemma** | Local properties compose to global property |
| **Admitted Proof** | Proof using `assume` (not mechanized) |

______________________________________________________________________

## Appendix A: Proof Inventory (Current)

| Lemma / Theorem | File | Status |
|-----------------|------|--------|
| `lemma_next_version_monotonic` | `get_prior_deps.rs` | ✅ Proven |
| `lemma_max_seq_num_lt_u64_max` | `get_prior_deps.rs` | ✅ Proven |
| `lemma_get_prior_deps_satisfies_post` | `get_prior_deps.rs` | ✅ Proven |
| `lemma_complete_and_notify_preserves_ordering` | `task_ordering.rs` | ✅ Proven |
| `lemma_dependency_controller_preserves_monotone` | `next_writer.rs` | ✅ Proven |
| `lemma_per_object_properties_lift_to_refinement` | `lifting.rs` | ✅ Proven |
| `theorem_deterministic_execution` | `lifting.rs` | ✅ Proven |

> For a full proof inventory and validation results, see `docs/engineering_plan.md`.

______________________________________________________________________

## Appendix B: Verification Checklist

### Phase 1 Completion Criteria ✅

- [x] Core induction proofs completed
- [x] Dependency tracking postcondition proven
- [x] Task ordering invariant proven

### Phase 2 Completion Criteria ✅

- [x] Sequential reference model defined
- [x] Next-writer abstraction proven
- [x] Forward simulation proven
- [x] Global lifting lemma proven
- [x] Refinement theorem proven
- [x] End-to-end determinism documented

### VerusSync Track Snapshot ✅

- [x] Transition-backed Phase B proof step in `sync/vdc_exec.rs`
- [x] Linearized Phase B wrapper in `sync/vdc_exec.rs`
- [x] Concrete no-precondition harnesses in `sync/harness.rs` for `ignore_prior` and `ignore_next` branches
- [x] Overflow-bound helper lemma in `get_prior_deps.rs`
- [x] Phase C refinement bridge lemmas in `sync/refines_spec.rs`
- [x] Phase C theorem-reuse bridge to existing refinement/lifting theorem path
- [x] Phase D interleaving harness expansion in `sync/harness.rs`

### Current Verification Snapshot ✅

- [x] `verus --crate-type lib mod.rs` → `verification results:: 105 verified, 0 errors`
