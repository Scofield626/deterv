# Design

We present a framework for verifying deterministic execution of concurrent tasks.
Given a reference total order over tasks — as required by deterministic databases, state-machine replication, and blockchain execution engines — the framework proves that the final state is identical regardless of the runtime schedule.
The core abstraction is a Hoare-style boundary contract at the commit point, which decomposes the global determinism goal into independent per-object properties and connects them via refinement to a sequential reference execution.
We describe the design using Verus pseudocode.
The key results are tool-agnostic and rely only on Hoare logic, ghost variables, and quantifiers (PoWER).

## Overview

The design has three layers.
The *framework layer* (§Ghost State and Boundary Contract, §Refinement) defines the per-object ghost mechanism, the commit contract that workers invoke, and the refinement theorem connecting concurrent commits to sequential execution.
The *store-integrated exec API* (§Store-Integrated Exec API) unifies the trusted runtime effect (writing to a user-provided store) with the verified ghost advancement in a single call, using typestate to structurally enforce write-path exclusivity.
An example implementation (§Example: Pessimistic Verified Runtime) instantiates these layers as a pessimistic, signal-based concurrent runtime verified end-to-end in Verus.

## Per-Object Local Reasoning

The central design decision is to represent each dependency as a versioned key `(O, v)` naming one object at one version.
Because each key names a single object, the dependency chain for each object is entirely independent: writers to object O form a version-ordered chain, and tasks that share no common objects have no dependency between them.
This decomposes the global determinism goal into independent per-object properties.
If object O has N writers in the reference order and each writer advances O's committed version by one, the final committed version equals `initial + N`, which is exactly the version produced by the last writer to O in the reference log.

This decomposition is the enabling decision for everything that follows: the ghost state stores one version per object (not per task or per key), the boundary contract reasons about one object at a time, the refinement proof lifts per-object equality to global equality, and — critically — the ghost mechanism splits authority per object so that workers commit independently with no shared mutable access.

## Ghost State and Boundary Contract

### Specification target

The determinism theorem is stated over `DepState`, a ghost map from objects to committed versions.
`DepState` is the *specification target* — the proof goal is expressed in terms of it — but workers never mutate `DepState` directly.
Whether a dependency `(obj, ver)` has been resolved is derived from the committed version by checking `ver <= head[obj]`, a pure function of the monotone `head` map.

```rust
ghost struct DepState {
    head: Map<ObjId, Version>,
}
spec fn resolved(s: DepState, obj: ObjId, ver: Version) -> bool {
    s.head.contains_key(obj) && ver <= s.head[obj]
}
```

A key design principle is *ghost state economy*: ghost state is never garbage-collected, so any design that accumulates per-task completion records or per-key resolution flags grows as O(tasks + versions), which degrades verifier performance as the system scales.
Deriving resolution from `head` keeps the entire ghost state at O(objects) regardless of how many tasks execute.

### Per-object authority

Because dependency chains are independent per object, the ghost authority can be split per object as well.
Following PoWER's per-key authority pattern, each object owns an `AtomicInvariant` holding a `GhostVarAuth` (the authoritative version), and each task carries a `WriteFrag` per written object holding the corresponding `GhostVar` fragment.
The invariant and fragment form a matched pair: the fragment can only advance when it agrees with the authority, and advancing updates both atomically.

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

`WriteFrag` is a *linear ghost token*: Verus's `tracked` mode enforces affine ownership at compile time, so passing a fragment by value into a function statically prevents any subsequent use.
This rules out double-advancement by the type system rather than by a runtime check.

### Per-object commit: the mechanism

The boundary operation that workers invoke is `commit_one`: a per-object commit that opens the invariant, asserts agreement between fragment and authority, and updates both to the next version.
Because each object's invariant is independent, workers writing disjoint objects call `commit_one` concurrently with no shared mutable access.

```rust
fn commit_one(
    Tracked(inv): Tracked<&ObjInvariant>,
    Tracked(frag): Tracked<WriteFrag>,
) -> (result: Tracked<WriteFrag>)
    requires frag.wf(), frag.obj == inv.constant().0,
             frag.version().value < u64::MAX,
    ensures  result@.version() == frag.version() + 1,
```

A task writing N objects calls `commit_one` N times — once per written object.
Each call's postcondition — advancing the version by one — establishes the precondition of the next writer to that object, whose fragment requires the version the prior writer just produced.
This creates a sequential inductive chain per object: the proof proceeds by induction over the reference total order despite concurrent execution.
Monotonicity (versions only increase) guarantees that a resolved dependency remains resolved, so a satisfied precondition cannot be invalidated by concurrent steps.

### Ordering obligation: the permit

The per-object mechanism (`commit_one`) advances versions but does not itself check whether a task's dependencies are satisfied — it only requires that the fragment version matches the authority.
A separate ordering obligation, expressed through a `Permit` ghost token, defines *when* the mechanism may be invoked.

```rust
ghost struct Permit {
    deps:   Map<ObjId, Version>,   // predecessor versions this task depends on
    writes: Set<ObjId>,            // objects this task will advance
}
```

The ordering obligation requires that all dependencies in the permit are resolved before the task commits:

```rust
spec fn all_deps_resolved(s: DepState, permit: Permit) -> bool {
    forall|obj| permit.deps.contains_key(obj) ==> resolved(s, obj, permit.deps[obj])
}
```

The permit is also linear (`tracked`), preventing reuse.
The framework defines the obligation; the *runtime* discharges it.
In pessimistic systems, signal-based blocking ensures dependencies are resolved before the worker reaches `commit_one`; in optimistic systems, snapshot validation at commit time establishes the same condition.
In both cases, the per-object mechanism is identical — only the means of satisfying `all_deps_resolved` differs.
This separation is what makes the design mechanism-agnostic: the framework specifies what must hold (permit precondition), the per-object mechanism does the work (`commit_one`), and the runtime provides the glue between them.

## Refinement

The per-object properties compose into a global refinement theorem.
The bridge between per-object fragment advances and the specification-level `DepState` is a refinement lemma: advancing each fragment independently produces the same version map as `advance_head`, the specification-level operation that bumps `head[obj]` by one for each written object.

```rust
proof fn lemma_advance_write_frags_refines_head(frags: WriteFragList)
    ensures
        advance_write_frag_versions(frags) == advance_head(frags.versions(), frags.objs()),
```

This bridges the concurrent mechanism (N independent `commit_one` calls) to the sequential specification (`advance_head` over the write set), allowing the determinism theorem to be stated purely in terms of `DepState`.

The abstraction function that maps `DepState` to the sequential model is a direct projection — `head` *is* the committed state — requiring no extra computation:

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
No cross-object reasoning is needed; the global result follows directly from the per-object properties and the structure of the versioned-key abstraction.

## Store-Integrated Exec API

The framework layer so far is purely ghost — it proves ordering but produces no runtime effects.
A real system must also apply writes to storage, raising the question of where to draw the trust boundary.
The key insight is to separate *when* effects happen (verified) from *what* those effects are (trusted).
The framework verifies that the store is called in dependency-consistent order — that each object is written exactly once per version, in the correct sequence — but does not verify the store's implementation.
This separation is what makes the framework usable with arbitrary backends (in-memory map, database, distributed KVS): the ordering guarantee holds regardless of what the store does internally.

### Typestate store handle

The store is abstracted behind a `CommitStore` trait that the user implements for their storage backend.
A `StoreHandle` wrapper, parameterized by a typestate marker, makes the store visible to Verus as an opaque `external_body` type.
The typestate split enforces write-path exclusivity at the type level:

```rust
struct ReadOnly;   // marker: body can only read
struct ReadWrite;  // marker: framework can read and write

#[verifier::external_body]
struct StoreHandle<S: CommitStore, Mode> { inner: S }

impl<S: CommitStore> StoreHandle<S, ReadOnly> {
    fn read(&self, obj: &ObjId) -> Option<S::Value>;
    // No apply method — writes are structurally impossible
}

impl<S: CommitStore> StoreHandle<S, ReadWrite> {
    fn apply(&self, task_id: u64, writes: &Vec<(ObjId, S::Value)>);
    fn read(&self, obj: &ObjId) -> Option<S::Value>;
}
```

The task body's type requires `&StoreHandle<S, ReadOnly>` — it can read from the store but the compiler rejects any attempt to call `apply`, since that method does not exist on the `ReadOnly` variant.
The downgrade from `ReadWrite` to `ReadOnly` happens inside `invoke_task_body`, the trusted (`external_body`) wrapper that invokes the user closure.
Since `Mode` is a phantom type parameter, `StoreHandle<S, ReadOnly>` and `StoreHandle<S, ReadWrite>` have identical runtime representation — the downgrade is a zero-cost reinterpretation, not a data copy or borrow.
No aliasing concern arises: the `ReadOnly` reference exists only for the duration of the body call and is gone before `commit_effects_concurrent` uses the `ReadWrite` handle.
This makes write-path exclusivity a type-level guarantee: the body *cannot* bypass the returned write vector, moving this property from a trust assumption to a compiler-checked invariant.

### Pure computation and the linking precondition

The typestate split enables a clean task model.
The body is a pure computation `FnOnce(&StoreHandle<S, ReadOnly>) -> (T, Vec<(ObjId, Value)>)` — it reads from the store and returns its writes as data.
Because the body cannot write through the handle, the returned write vector is the *only* channel for effects.
This enables a linking precondition — `write_data_objs(writes) == permit.writes` — that formally bridges the runtime and ghost worlds: the framework verifies that the set of objects being written to the store is exactly the set authorized by the ghost proof.
Without the typestate split, the body could perform writes through the handle directly, and this bridge would be unsound.

### Commit entry point

The commit boundary is an `exec fn` that performs two actions in a single call: apply the task's writes to the store (runtime, trusted), and advance per-object ghost fragments (verified).

```rust
fn commit_effects_concurrent<S: CommitStore>(
    store: &StoreHandle<S, ReadWrite>,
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
    let (value, writes) = invoke_task_body(&store, body);// body sees ReadOnly view
    commit_effects_concurrent(&store, task_id, &writes,
        Tracked(invariants), frags);                     // store + ghost commit
    notify_successors(exec_bundle.next_handles);         // unblock successors
    value
}
```

**Ghost state at each phase.**
At registration, the coordinator distributes initial-version fragments from the pool for first writers; subsequent writers receive advanced fragments transferred through predecessor signals.
At commit, each object's `WriteFrag` is advanced through its `ObjInvariant` via `commit_one`, and the store receives a single batched `apply` call.

**Progress.**
The framework guarantees safety — if all tasks commit, the result is deterministic — but liveness (every task eventually commits) depends on the runtime.
For the pessimistic runtime, progress follows from a structural argument: dependencies only point backward in the reference total order, so the wait graph is acyclic by construction.
A task waits only on signals from predecessors that are strictly earlier in the reference order; those predecessors in turn wait only on their own earlier predecessors.
No cycle is possible, so deadlock is excluded as long as the thread pool can make progress on at least one ready task.

**Trust surface.**
The verification boundary separates four layers: (1) the framework contract and refinement theorem (fully verified), (2) the pessimistic protocol invariants (fully verified), (3) the per-object concurrent commit and signal-fact protocol (fully verified), and (4) the exec substrate — thread pool, concurrent map, blocking signals, and store — which is trusted.
The trusted substrate consists of `external_body` wrappers around standard concurrency primitives (`std::sync`, `crossbeam-channel`, `DashMap`) and the user-provided `CommitStore`.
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
