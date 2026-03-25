# Design

We present a framework for verifying deterministic execution of concurrent tasks.
Given a reference total order over tasks — as required by deterministic databases, state-machine replication, and blockchain execution engines — the framework proves that the final state is identical regardless of the runtime schedule.
The core abstraction is a Hoare-style boundary contract at the commit point, which decomposes the global determinism goal into independent per-object properties and connects them via refinement to a sequential reference execution.
We describe the design using Verus pseudocode.
The key results are tool-agnostic and rely only on Hoare logic, ghost variables, and quantifiers (PoWER).

## Overview

The design has three layers.
The *framework layer* (§Ghost State – §Global Refinement) defines the ghost state, boundary contract, and refinement theorem independent of any runtime.
The *concurrent ghost layer* (§Concurrent Ghost Advancement) decomposes the shared ghost mutation into per-object authority tokens so that workers can advance ghost state independently without shared mutable access.
The *store-integrated exec API* (§Store-Integrated Exec API) unifies the trusted runtime effect (writing to a user-provided store) with the verified ghost advancement in a single call.
An example implementation (§Example: Pessimistic Verified Runtime) instantiates these layers as a pessimistic, signal-based concurrent runtime verified end-to-end in Verus.

## Per-Object Local Reasoning

The central design decision is to represent each dependency as a versioned key `(O, v)` naming one object at one version.
Because each key names a single object, the dependency chain for each object is entirely independent: writers to object O form a version-ordered chain, and tasks that share no common objects have no dependency between them.
This decomposes the global determinism goal into independent per-object properties.
If object O has N writers in the reference order and each writer advances O's committed version by one, the final committed version equals `initial + N`, which is exactly the version produced by the last writer to O in the reference log.

This decomposition is the enabling decision for everything that follows: the ghost state stores one version per object (not per task or per key), the boundary contract reasons about one object at a time, the refinement proof lifts per-object equality to global equality, and the concurrent ghost mechanism splits authority per object so that workers commit independently.

## Ghost State

The ghost state has two components: a shared `DepState` that tracks per-object committed versions, and ephemeral `Permit` tokens carried by each task.
`DepState` maintains a single monotonically increasing version number per object, representing how far that object's commit chain has advanced.
A `Permit` is a linear ghost token holding the task's predecessor dependencies and write set; it is consumed at the commit boundary and cannot be reused, preventing double-advancement.

A key design principle is *ghost state economy*: ghost state is never garbage-collected, so any design that accumulates per-task completion records or per-key resolution flags grows as O(tasks + versions), which degrades verifier performance as the system scales.
Instead, whether a dependency key `(o, v)` has been resolved is derived from the committed version by checking `v <= head[o]` — a pure function of the monotone `head` map.
No per-key map or per-task record is needed.
The entire ghost state is O(objects) regardless of how many tasks execute.

```rust
ghost struct DepState {
    head: Map<ObjId, Version>,
}
ghost struct Permit {
    deps:   Map<ObjId, Version>,
    writes: Set<ObjId>,
}
spec fn resolved(s: DepState, obj: ObjId, ver: Version) -> bool {
    s.head.contains_key(obj) && ver <= s.head[obj]
}
```

## Boundary Contract

The boundary operation is called by a task to commit its effects and advance the ghost state.
Its precondition requires that every dependency in the task's permit is resolved; its postcondition advances `head` by one for each written object and records task completion.

```rust
proof fn commit_effects_ghost(
    tracked dep_state: &mut DepState,
    tracked permit: Permit,
)
    requires
        forall|obj| permit.deps.contains_key(obj) ==>
            resolved(*old(dep_state), obj, permit.deps[obj]),
    ensures
        forall|obj| permit.writes.contains(obj) ==>
            dep_state.head[obj] == old(dep_state).head[obj] + 1,
```

Each task's postcondition — advancing `head[O]` to `initial + k` for the k-th writer — establishes the precondition of the (k+1)-th writer, whose permit requires `(O, initial + k) <= head[O]`.
This creates a sequential inductive chain: the proof proceeds by induction over the reference total order despite concurrent execution.
Monotonicity (`head` only increases) guarantees that a resolved key remains resolved, so a satisfied precondition cannot be invalidated by concurrent steps.

This contract is mechanism-agnostic.
In pessimistic systems, the scheduler processes tasks in reference order, constructing each permit with the correct predecessor versions before the task blocks on resolution; in optimistic systems, speculative execution proceeds freely and the validated snapshot versions become the permit's deps at commit time.
In both cases, the boundary contract is identical: the runtime resolution mechanism (blocking or validation) is trusted but unverified, and the proof obligation reduces to showing that the boundary is invoked only when its precondition holds.

## Global Refinement

The per-object properties compose into a global refinement theorem via a lifting lemma: if every object's committed version matches the version produced by the sequential reference execution, then the entire concurrent state equals the sequential execution.
The abstraction function `alpha` that maps ghost state to the sequential model is a direct projection — `head` *is* the committed state — requiring no extra computation.

```rust
spec fn abstraction(s: DepState) -> ExecutionState {
    ExecutionState { object_versions: s.head, executed_tasks: s.completed_tasks }
}

proof fn theorem_deterministic_execution(dep_state: DepState, log: Seq<Transaction>)
    requires
        forall|obj| per_object_version_correct(dep_state, log, obj),
    ensures
        abstraction(dep_state) == sequential_execution(log),
```

An inductive trace lemma (`lemma_inductive_n_tasks`) discharges the precondition: for any valid execution trace where each step applies `advance_head` with the transaction's write set, the per-object version correctness predicate holds for the final state.
A schedule-independence lemma (`lemma_adjacent_swap`) shows that swapping adjacent independent transactions (disjoint write sets) in the reference log preserves the sequential execution, confirming that only conflicting tasks require ordering.
No cross-object reasoning is needed; the global result follows directly from the per-object properties and the structure of the versioned-key abstraction.

## Concurrent Ghost Advancement

The sequential boundary contract takes `&mut DepState` — a single mutable ghost reference — which would serialize all ghost commits even when workers write disjoint objects.
The per-object key abstraction makes a solution natural: because dependency chains are already independent per object, the ghost authority can be split per object as well.
Following PoWER's per-key authority pattern, each object owns an `AtomicInvariant` holding a `GhostVarAuth` (the authoritative version), and each task carries a `WriteFrag` per written object holding the corresponding `GhostVar` fragment.

```rust
tracked struct ObjVersionInner {
    tracked auth: GhostVarAuth<Version>,  // authoritative version, inside invariant
}
type ObjInvariant = AtomicInvariant<(ObjId, int), ObjVersionInner, ObjVersionPred>;

tracked struct WriteFrag {
    ghost obj: ObjId,
    tracked frag: GhostVar<Version>,      // fragment: agrees with auth, carries version
}
```

A per-object commit operation, `commit_one`, opens the invariant, asserts agreement between fragment and authority (`agree`), and updates both to the next version (`update`).
Because each object's invariant is independent, workers writing disjoint objects perform ghost commits with no shared mutable access.

```rust
fn commit_one(
    Tracked(inv): Tracked<&ObjInvariant>,
    Tracked(frag): Tracked<WriteFrag>,
) -> (result: Tracked<WriteFrag>)
    requires frag.wf(), frag.obj == inv.constant().0,
    ensures  result@.version() == frag.version() + 1,
```

A refinement lemma closes the gap between the two ghost representations: advancing each fragment independently produces the same version map as `advance_head`, the operation used in the sequential boundary contract.
This is the bridge that connects per-object concurrent commits to the global determinism theorem.

```rust
proof fn lemma_advance_write_frags_refines_head(frags: WriteFragList)
    ensures
        advance_write_frag_versions(frags) == advance_head(frags.versions(), frags.objs()),
```

## Store-Integrated Exec API

The framework layer so far is purely ghost — it proves ordering but produces no runtime effects.
A real system must also apply writes to storage, raising the question of where to draw the trust boundary.
The key insight is to separate *when* effects happen (verified) from *what* those effects are (trusted).
The framework verifies that the store is called in dependency-consistent order — that each object is written exactly once per version, in the correct sequence — but does not verify the store's implementation.
This separation is what makes the framework usable with arbitrary backends (in-memory map, database, distributed KVS): the ordering guarantee holds regardless of what the store does internally.

To make this separation formal, the commit boundary becomes an `exec fn` that performs two actions in a single call: (1) apply the task's writes to a user-provided store (runtime, trusted), and (2) advance per-object ghost fragments (verified).
The store is abstracted behind a `CommitStore` trait; a `StoreHandle` wrapper makes it visible to Verus as an opaque `external_body` type, following the same pattern used for other trusted substrate (thread pool, concurrent map, blocking signals).

A prerequisite for this design is making the task's writes *explicit*.
If the task body were an opaque closure `FnOnce() -> T` with hidden side effects, there would be no way to verify that the runtime writes correspond to the ghost permit's write set.
Instead, the body is a pure computation `FnOnce(&StoreHandle) -> (T, Vec<(ObjId, Value)>)` that reads from the store and returns its writes as data.
This enables a linking precondition — `write_data_objs(writes) == permit.writes` — that formally bridges the runtime and ghost worlds: the framework can verify that the set of objects being written to the store is exactly the set authorized by the ghost proof.
Without explicit writes, this bridge would not exist, and the ghost ordering proof would be disconnected from actual execution.

```rust
fn commit_effects_concurrent<S: CommitStore>(
    store: &StoreHandle<S>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(invariants): Tracked<Seq<ObjInvariant>>,
    frags: WriteFragList,
) -> (result: WriteFragList)
    requires frags.wf(), frags.no_overflow(),
             write_frags_match_invariants(invariants, frags),
    ensures  forall|obj| frags.objs().contains(obj) ==>
                 result.versions()[obj] == frags.versions()[obj] + 1,
{
    store.apply(task_id, writes);                        // runtime (trusted)
    commit_effects_concurrent_ghost(invariants, frags)   // ghost (verified)
}
```

The two layers compose independently: the store does not know about fragments, and the fragments do not know about the store.
The entire proof structure is *purely additive*: all ghost state (`Tracked<>`, `WriteFrag`, `ObjInvariant`) is erased at runtime via Verus's `Tracked<T> = PhantomData<T>` semantics, so the exec code path is identical to a non-verified runtime.
The only runtime cost is the store call itself — the ordering proof adds zero overhead.

## Example: Pessimistic Verified Runtime

We instantiate the framework as a pessimistic, signal-based concurrent runtime with 103 verified functions and 0 verification errors.
The coordinator processes tasks in reference order (sequential spawn); workers execute concurrently.

**Lifecycle.**
Each task follows a fixed sequence: the coordinator registers the task in a dependency controller (tracking per-object versions), distributes `WriteFrag` tokens from a fragment pool, and submits the task to a thread pool.
The worker waits on one-shot blocking signals from predecessor tasks, executes a pure-computation body that reads from the store and returns write data, calls `commit_effects_concurrent` (applying writes and advancing ghost fragments), and signals successor tasks.

```rust
// Coordinator (sequential -- defines the reference order)
fn spawn_task_verified_concurrent(pool, store, vdc, task_spec, task_id,
    Tracked(vdc_state), Tracked(conc_state), body)
{
    let reg = register_task_concurrent(vdc, task_spec, task_id,
        Tracked(vdc_state), Tracked(conc_state));       // distribute frags
    pool.submit(move || run_registered_task_concurrent(
        store, vdc, task_id, obj_versions, reg, body))  // submit to pool
}

// Worker (concurrent -- parallel execution)
fn run_registered_task_concurrent(store, vdc, task_id, obj_versions,
    exec_bundle, Ghost(invariants), Tracked(initial_frags), body)
{
    wait_on_prior_handles(exec_bundle.prior_handles);    // block on deps
    let (value, writes) = invoke_task_body(store, body); // pure computation
    commit_effects_concurrent(store, task_id, writes,
        Tracked(invariants), frags);                     // store + ghost commit
    notify_successors(exec_bundle.next_handles);         // unblock successors
    value
}
```

**Ghost state at each phase.**
At registration, the coordinator distributes initial-version fragments from the pool for first writers; subsequent writers receive advanced fragments transferred through predecessor signals.
At commit, each object's `WriteFrag` is advanced through its `ObjInvariant` via `commit_one`, and the store receives a single batched `apply` call.

**Trust surface.**
The verification boundary separates four layers: (1) the framework contract and refinement theorem (fully verified), (2) the pessimistic protocol invariants (fully verified), (3) the per-object concurrent commit and signal-fact protocol (fully verified), and (4) the exec substrate — thread pool, concurrent map, blocking signals, and store — which is trusted.
The trusted substrate consists of 14 `external_body` wrappers around standard concurrency primitives (`std::sync`, `crossbeam-channel`, `DashMap`) and the user-provided `CommitStore`.
This follows the standard Verus systems pattern: verify the ghost protocol end-to-end, trust the OS and concurrency substrate.

**Verification chain.**
The end-to-end proof connects worker-level commits to the determinism theorem.
The following diagram traces the chain from a single worker's commit call up to the global determinism result, annotating each link with its trust status:

```
Worker calls commit_effects_concurrent(store, task_id, writes, invariants, frags)
    │
    ├─ store.apply(task_id, writes)                      ← runtime effect (trusted)
    │
    └─ commit_effects_concurrent_ghost(invariants, frags)           ← VERIFIED
         │
         ├─ for each object: commit_one(inv, frag)                  ← VERIFIED
         │     opens AtomicInvariant, agrees GhostVar, advances by +1
         │
         └─ result: WriteFragList where
              result.versions()[obj] == frags.versions()[obj] + 1
                                                         │
    lemma_advance_write_frags_refines_head ──────────────┘          ← VERIFIED
         │
         └─ advance_write_frag_versions(frags)
              == advance_head(frags.versions(), frags.objs())
              ╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌
              per-object fragments refine to sequential advance_head
                                                         │
    This IS what commit_effects_ghost does ───────────────┘
         │
         └─ dep_state.head = advance_head(old_head, writes)
                                                         │
    lemma_inductive_n_tasks ─────────────────────────────┘          ← VERIFIED
         │
         └─ for all obj:
              per_object_version_correct(final_state, log, obj)
              ╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌
              N steps of advance_head in reference order produce
              head[obj] == initial + count_writers(log, obj)
                                                         │
    theorem_deterministic_execution ─────────────────────┘          ← VERIFIED
         │
         └─ abstraction(dep_state) == sequential_execution(log)
              ╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌╌
              per-object equality lifts to global state equality
              any concurrent schedule produces the sequential result
```

Each link is machine-checked by Verus.
The only trusted pieces are the store, the blocking substrate, and the user-supplied task body.
