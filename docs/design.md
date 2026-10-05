# Design

We present a framework for verifying deterministic execution of concurrent tasks.
Given a reference total order over tasks (as required by deterministic databases, state-machine replication, and blockchain execution engines), the framework proves that final versions and completion evidence agree regardless of the runtime schedule.
Equality of stored values additionally depends on the assumptions in [task-semantics.md](task-semantics.md).
The core abstraction is a Hoare-style boundary contract at the commit point, which decomposes the global determinism goal into independent per-object properties and connects them via refinement to a sequential reference execution.
We describe the design using Verus pseudocode.
The abstract presentation retains write/version terminology; the current runtime advances a version for every declared accessor, including readers.
The key results are tool-agnostic and rely only on Hoare logic, ghost variables, and quantifiers (PoWER).

## Overview

The design has three layers.
The *framework layer* (§Ghost State and Boundary Contract, §Refinement) defines the per-object ghost mechanism, the commit contract that workers invoke, and the refinement theorem connecting concurrent commits to sequential execution.
The *store-integrated exec API* (§Store-Integrated Exec API) unifies the trusted runtime effect (writing to a user-provided store) with the verified ghost advancement in a single call, using a checked task store interface and explicit restrictions on captured references to shared store state.
An example implementation (§Example: Pessimistic Verified Runtime) instantiates these layers as a pessimistic, signal-based concurrent runtime verified end-to-end in Verus.

## Per-Object Local Reasoning

The central design decision is to represent each dependency as a versioned key `(O, v)` naming one object at one version.
Because each key names a single object, the dependency chain for each object is entirely independent: writers to object O form a version-ordered chain, and tasks that share no common objects have no dependency between them.
This decomposes the global determinism goal into independent per-object properties.
If object O has N writers in the reference order and each writer advances O's committed version by one, the final committed version equals `initial + N`, which is exactly the version produced by the last writer to O in the reference log.

This decomposition is the enabling decision for everything that follows: the ghost state stores one version per object (not per task or per key), the boundary contract reasons about one object at a time, the refinement proof lifts per-object equality to global equality, and, critically, the ghost mechanism splits authority per object so that workers commit independently with no shared mutable access.

## Ghost State and Boundary Contract

### Specification target

The runtime's final theorem compares an `ExecutionState` with sequential execution of the registration log.
This state contains the harvested object versions and completed-task IDs.
Workers advance distributed object authorities; they do not mutate this final snapshot.
The live committed-version model is the product of the object protocols, projected through `gsm::head`.
The controller's registration map records expected future versions and is separate from committed state.

### Per-object authority

Because dependency chains are independent per object, the ghost authority can be split per object as well.
The split follows a two-part pattern, adapted from PoWER's per-key authority design.

The first part is the *authority*: each object holds an `ObjectVersion::authority` token inside an `AtomicInvariant`.
This is the single source of truth for that object's committed version.
The verified `ObjectVersion` protocol in `framework/gsm.rs` generates this token and its matching access token.
`AuthorityId` names the protocol's `InstanceId`, which connects both tokens to the same object authority.
The invariant makes the authority accessible from any thread, while the `AtomicInvariant` protocol ensures that only one thread can open it at a time.

```rust
tracked struct ObjVersionInner {
    tracked instance: ObjectVersion::Instance,
    tracked auth: ObjectVersion::authority,
}
type ObjInvariant = AtomicInvariant<(ObjId, AuthorityId), ObjVersionInner, ObjVersionPred>;
```

The second part is the *access permit*: each task carries one `AccessPermit` per accessed object, containing an `ObjectVersion::access` token.
The protocol invariant requires this token's version to equal the authority's version.
An access permit is a claim that says "I know this object is at version V, and I am authorized to advance it."
The access permit can only be used when its version matches the authority, and using it advances both to the next version atomically.

```rust
tracked struct AccessPermit {
    ghost obj: ObjId,
    ghost auth_id: AuthorityId,
    tracked token: ObjectVersion::access,
}
```

Access permits are linear: Verus's `tracked` mode enforces affine ownership at compile time, so passing an access permit by value into a function statically prevents any subsequent use.
This rules out double-advancement by the type system rather than by a runtime check.

### Per-object commit: the mechanism

The boundary operation that workers invoke is `commit_one`: it opens the invariant and invokes `ObjectVersion::advance` with both tokens.
The transition advances both versions by one and requires that the version does not overflow.
Because each object's invariant is independent, workers writing disjoint objects call `commit_one` concurrently with no shared mutable access.

```rust
fn commit_one(
    Tracked(inv): Tracked<&ObjInvariant>,
    Tracked(permit): Tracked<AccessPermit>,
) -> (result: Tracked<AccessPermit>)
    requires permit.wf(), permit.obj == inv.constant().0,
             permit.version().value < u64::MAX,
    ensures  result@.version() == permit.version() + 1,
```

A task accessing N objects calls `commit_one` N times, once per accessed object.
Each call advances the version required by the next accessor, including read-only accesses.
This creates a sequential inductive chain per object: the proof proceeds by induction over the reference total order despite concurrent execution.
Monotonicity (versions only increase) guarantees that a resolved dependency remains resolved, so a satisfied precondition cannot be invalidated by concurrent steps.

### Ordering obligation: the task permit

The per-object mechanism (`commit_one`) is intentionally minimal: it advances versions whenever the access permit matches the authority, but it says nothing about whether the task has the *right* to commit at this point in the execution.
Consider a task that reads object A and writes object B.
The `commit_one` call for B only checks B's access permit version; nothing in that call verifies that A's writer has already committed.
The runtime discharges this ordering obligation by acquiring the exact predecessor permit for every object in the task's declared access set.
Registration binds those permits to the reference-prefix versions and the run's object authorities.
The worker holds the full set through callback execution, physical application, and all version advances.
It then publishes successor permits and constructs completion evidence.
There is no separate `TaskPermit` type in the implementation.

## Refinement

The GSM composes the object protocols mathematically and projects their authorities through `gsm::head`.
Its `lemma_init` and `lemma_next` prove the initial projection and each local step's global effect, preserving all other objects.
`commit_one` invokes the generated transition with the actual authority and access tokens.
The two-object proof in `tests/verus/gsm.rs` composes these calls with the projection lemmas.
This establishes per-object transitions, not one atomic whole-task step or a global runtime execution trace.

`VdcState::finish` proves final version and completion equality from registration history, successful joins, and harvested terminal permits.
It constructs `ExecutionState` directly and calls `lemma_runtime_refines_sequential` through the harvest helper.
That algebraic lemma uses access counts, completed-task IDs, and sparse-map well-formedness to prove equality with `sequential_execution`.
The theorem also identifies the GSM projection of terminal object states with the final reference version map.
There is no additional `DepState` representation or identity abstraction.

Versions count every declared access, including read-only accesses.
They do not establish stored-value equality.
The [conditional value argument](task-semantics.md#conditional-value-determinism) uses induction over log positions under explicit task and storage assumptions.
It remains a written argument outside Verus.
Cross-object dependencies enter through each task's complete declared input map.

## Store-Integrated Exec API

Both pessimistic and optimistic schemes share a common structure: each task has an *effects boundary*, the moment the system commits to producing externally visible state changes and unblocks successor tasks.
At this boundary, ordering constraints must hold.
Writes to shared store state need not form an atomic batch: compliant successors cannot observe a partial batch because the worker retains all access permits until application finishes.
This maps naturally to a Hoare-style contract: the precondition encodes the ordering facts that must already hold (predecessor dependencies resolved in pessimistic systems, snapshot still valid in optimistic ones), and the postcondition commits the task's effects and resolves successor dependency slots, establishing the preconditions of downstream tasks.

The store-integrated exec API makes this contract concrete.
It expresses the effects boundary as a single callable `exec fn`, `commit_effects`, whose Hoare-style pre/postconditions are machine-checked by Verus.
Because the contract shape is mechanism-agnostic (pessimistic waiting and optimistic validation are both just ways to satisfy the same precondition), a single API serves both designs.
The framework verifies that the store is called in dependency-consistent order (each returned write batch applied before advancing access permits) but does not verify the store's implementation, making it usable with different representations of shared store state.

### Store handle and task interface

The shared store state is the concrete mapping from object IDs to their current values.
The user implements `CommitStore::store_read` and `CommitStore::store_apply` to read and update this state.

`TaskStore` gives each task access to shared store state limited by that task’s declared access set.
`CommitStore` provides the underlying read/write operations, without knowing which task is calling or what it may access.

For example, suppose a task declares access only to object `A`:

| Interface given to the task | What happens |
|---|---|
| `&impl CommitStore` | It can call `store_read(B)` or `store_apply(...)` directly. |
| `&TaskStore` | Reading `B` is rejected, and no write method is exposed. |

A `StoreHandle` wrapper, parameterized by a typestate marker, makes the store visible to Verus as an opaque `external_body` type.
Tasks borrow a `TaskStore` facade that checks reads against the declared access list:

```rust
struct ReadWrite;  // marker: framework can read and write

#[verifier::external_body]
struct StoreHandle<S: CommitStore, Mode> { inner: S }

struct TaskStore<'a, S: CommitStore> {
    store: &'a StoreHandle<S, ReadWrite>,
    access: &'a Vec<(ObjId, SeqNum)>,
}

impl<'a, S: CommitStore> TaskStore<'a, S> {
    fn read(&self, obj: &ObjId) -> Option<S::Value>; // checks declared access
    // No apply method: the body returns writes as data
}

impl<S: CommitStore> StoreHandle<S, ReadWrite> {
    pub(crate) fn apply(&self, task_id: u64, writes: &Vec<(ObjId, S::Value)>)
        -> Tracked<StoreWitness<S::Value>>;
    fn read(&self, obj: &ObjId) -> Option<S::Value>;
}
```

The task body's type requires `&TaskStore<S>`, which exposes reads but no `apply` method.
`invoke_task_body_with_store` constructs this borrowed facade and invokes the callback with a checked precondition; the former `ReadOnly` cast and trusted invocation wrapper have been removed.
`TaskStore::read` rejects undeclared reads before reading shared store state through `StoreHandle`.
These restrictions cover the supplied interface; access through captured references to shared store state or external writers remains excluded by the [task contract](task-semantics.md).

### Pure computation and the linking precondition

The task interface enables a clean task model.
The body has type `FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, Value)>)`: it reads from the store and returns its writes as data.
Under the task contract's determinism and no-bypass assumptions, the returned write vector is the only channel for effects.
`writes_within_access` checks the linking precondition, `write_data_objs(writes@).subset_of(permits.objs())`, before commit: every written object must have an acquired access permit.
The write set may be a strict subset of the access set, including empty for a read-only task; all access permits still advance.

### Commit entry point

The commit boundary is an `exec fn` that performs two actions in a single call: apply the task's writes to the store (runtime, trusted), and advance per-object access permits (verified).

```rust
fn commit_effects_concurrent<S: CommitStore>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(invariants): Tracked<Seq<Arc<ObjInvariant>>>,
    permits: AccessPermitList,
) -> (result: (AccessPermitList, Tracked<StoreWitness<S::Value>>))
    requires permits.wf(), permits.no_overflow(),
             write_data_objs(writes@).subset_of(permits.objs()),
             access_permits_match_invariants(invariants, permits),
    ensures  forall|obj| permits.objs().contains(obj) ==>
                 result.0.versions()[obj] == permits.versions()[obj] + 1,
{
    let witness = store.apply(task_id, writes);          // runtime (trusted)
    let advanced = commit_effects_concurrent_ghost(Tracked(invariants), permits);
    (advanced, witness)
}
```

The returned `StoreWitness` supplies local evidence of application for uniquely keyed writes; it does not establish final value equality on its own.
The full witness postcondition is in [commit.rs](../framework/commit.rs).

The two layers compose independently: the store does not know about access permits, and the access permits do not know about the store.
The entire proof structure is *purely additive*: all ghost state (`Tracked<>`, access permits, `ObjInvariant`) is erased at runtime via Verus's `Tracked<T> = PhantomData<T>` semantics, so the exec code path is identical to a non-verified runtime.
Ghost proofs are erased, but access validation has runtime cost: each read scans the declared access list, and write validation scans it once per returned write.

## Example: Pessimistic Verified Runtime

We instantiate the framework as a pessimistic, signal-based concurrent runtime whose protocol and dispatcher refinement are checked by Verus.
The coordinator processes tasks in reference order (sequential spawn); workers execute concurrently.

### Authority transfer via token state machines

A pessimistic runtime must hand each object's access permit from one writer to the next.
We present this transfer as an instance of Verus's *token state machine* pattern (`tokenized_state_machine!`): each `(obj, seq)` slot carries its own one-shot SM whose lifecycle `Pending → Ready → Taken` matches the permit's own publish/take lifecycle, and whose transitions consume exactly the capabilities the runtime exchanges.

```rust
tokenized_state_machine! { AuthorityProtocol {
    field phase: Phase,                      // Pending | Ready | Taken
    field authority: Option<AccessPermit>,    // stored while phase == Ready
    field publish_cap: Option<()>,           // one-shot capability for publisher
    field take_cap: Option<()>,              // one-shot capability for successor

    transition!{ publish(p: AccessPermit) { /* Pending → Ready, store p */ } }
    transition!{ take() -> AccessPermit    { /* Ready → Taken, yield authority */ } }
}}
```

The alignment between SM lifecycle and permit lifecycle is the design's leverage point.
Each transition fires at most once because `publish_cap` and `take_cap` are linear tokens consumed on use, and the SM invariants, derived mechanically from the transition definitions, tie the stored `authority` to the slot's `(obj, seq, auth_id)` whenever the slot is `Ready`.
A successor therefore withdraws the exact `AccessPermit` that the predecessor deposited, never a reconstruction, so no trusted step bridges wait-and-commit at the task boundary.
Per-slot SM instances compose with the per-object ghost authority of §Ghost State and Boundary Contract through the `auth_id` field: a taken permit is immediately proof-ready for `commit_one`, and the runtime's `wait_and_take → commit_effects_concurrent → publish_permit` sequence realizes one step of the authority chain without any intermediate lemma.

**Reusability boundary.**
All pessimistic runtimes share the same permit-passing shape (become eligible for `(obj, seq)`, take the permit, cross the commit boundary, publish the advanced permit for `(obj, seq + 1)`), so the authority-transfer SM stays constant across runtime variants that differ only in how they compute dependencies or index slots.
Optimistic runtimes become eligible by snapshot validation rather than slot waiting, so they should reuse the shared framework boundary (`commit_effects_concurrent`) but not this per-slot SM.

**Lifecycle.**
Each task follows a fixed sequence: the coordinator registers the task in a dependency controller (tracking per-object versions), registers authority cells and their one-shot capabilities, and submits the task to a thread pool.
The worker awaits one-shot notifications from predecessor tasks, executes a pure-computation body that reads from the store and returns write data, calls `commit_effects_concurrent` (applying writes and advancing access permits), and signals successor tasks.

```rust
// Coordinator (sequential, defines the reference order)
fn spawn_task_verified_concurrent(pool, store, vdc, task_spec, task_id,
    Tracked(vdc_state), Tracked(conc_state), body)
{
    let reg = register_task_concurrent(vdc, task_spec, task_id,
        Tracked(vdc_state), Tracked(conc_state));       // register cells + caps
    pool.submit(move || LocalFuture::new(run_registered_task_concurrent(
        store, vdc, task_id, obj_versions, reg, body)))  // submit to pool
}

// Worker (concurrent, parallel execution)
async fn run_registered_task_concurrent(store, vdc, task_id, obj_versions, exec_bundle,
    invariants, body)
{
    let permits = wait_and_take_prior_permits(exec_bundle).await; // exact published permits
    let (value, writes) = invoke_task_body_with_store(&store, &obj_versions, body);
    if !writes_within_access(&writes, &obj_versions) { reject_access(); }
    let (advanced, witness) = commit_effects_concurrent(&store, task_id, &writes,
        Tracked(invariants), permits);                     // store + ghost commit
    publish_successor_permits(exec_bundle, advanced);      // publish next authority
    value
}
```

The pseudocode omits cleanup and completion bookkeeping: cleanup requires acquired permits, and the worker returns `TaskCompletion` only after publishing successors.
Successful `TaskHandle::join_with_state` calls record this evidence in the controller state.

**Ghost state at each phase.**
At registration, the coordinator computes the prior and next authority slots and returns the matching `AuthorityCell`s plus their one-shot SM tokens.
Initial-version permits are pre-published into `(obj, INITIAL_VERSION)` cells at setup time, so every worker acquires authority the same way: by waiting on and taking the exact permit from its prior cells.
At commit, each object's access permit is advanced through its `ObjInvariant` via `commit_one`, and the store receives a single batched `apply` call.

**Progress.**
The framework guarantees safety (if all tasks commit, the result is deterministic) but not liveness (every task eventually commits), which depends on the runtime.
For the pessimistic runtime, progress follows from a structural argument: dependencies only point backward in the reference total order, so the wait graph is acyclic by construction.
A task waits only on signals from predecessors that are strictly earlier in the reference order; those predecessors in turn wait only on their own earlier predecessors.
No cycle is possible, but progress also requires that tasks complete successfully: a rejected or panicking task may hold permits and strand successors.
Closing prevents registration without waiting for workers; terminal harvest can block until publication.

**Trust surface.**
The verification boundary separates four layers: (1) the framework contract and refinement theorem (fully verified), (2) the pessimistic authority-cell protocol (fully verified), (3) the per-object concurrent commit mechanism (fully verified), and (4) the exec substrate (thread pool, concurrent map, async notifications, and store), which is trusted.
The trusted substrate consists of `external_body` wrappers around standard concurrency primitives (`std::thread`, `crossbeam-channel`, Tokio, `DashMap`) and the user-provided `CommitStore`.
This follows the standard Verus systems pattern: verify the ghost protocol end-to-end, trust the OS and concurrency substrate.
See [verus-tcb.md](verus-tcb.md) for the current trusted-code inventory.

**Verification chain.**
The runtime proof connects registration, worker execution, completion, and terminal collection:

```
Registration history
    └─ reference-prefix versions and per-object access counts

Worker acquires every predecessor permit
    ├─ invokes callback and validates returned write keys
    ├─ store.apply(task_id, writes)                     ← trusted storage
    ├─ commit_one for each object                      ← ObjectVersion::advance
    └─ publishes successor permits, returns completion evidence

Successful joins + terminal harvest
    └─ VdcState::finish
         ├─ lemma_harvested_refines_sequential
         │    └─ lemma_runtime_refines_sequential
         │         └─ final_state == sequential_execution(log)
         └─ gsm::head(terminal_objects) == reference final versions
```

The final proof uses collected permits and registration counts; it does not construct a global execution trace.
Reads and writes to shared store state and concurrency substrate contracts remain trusted; the callback invocation is checked.
Final value equality requires the separate [semantic argument](task-semantics.md), outside Verus mechanization.

## Async experiment

Dependency waits use verified `async fn` / `.await` control flow.
Tokio notifications, local executors, Crossbeam channels, and future boxing remain trusted wrappers.
The existing permit protocol and final refinement theorem still apply to completed runs.

Verus currently crashes when a verified future must satisfy `Send` ([issue #2323](https://github.com/verus-lang/verus/issues/2323)).
Each worker therefore creates and polls its own futures, receiving `Send` factory closures through a queue.
The original shared Crossbeam work queue and bounded result channels remain in place.
Workers register a Tokio notification before checking the queue, so an empty queue suspends its receiver without blocking local futures.
Any worker can claim queued work; a running future stays on its worker.
Awaiting each `LocalSet` drains its tasks at shutdown, without an additional task-tracking dependency.
Lifetime checking remains enabled.
The release also rejects verified `async` blocks and destructured `Tracked`/`Ghost` parameters on async functions.
`scripts/verus-async-support.sh` reproduces these three compiler limits alongside a passing named-function await control.
Async functions unpack proof arguments inside their bodies.
`LocalFuture` provides a concrete return type for factory contracts; direct `async` blocks remain inside trusted Rust implementations and harnesses.

Task bodies still use the synchronous `TaskStore` callback API and must not block a worker.
The draft ports dependency scheduling, not arbitrary async task bodies borrowing `TaskStore`.
Synchronous joins keep their existing API and Crossbeam result channel; terminal-permit collection uses a coordinator adapter.

Dropping a join handle detaches the task.
Explicit shutdown drains queued and detached tasks before stopping workers.
Dropping the pool without shutdown, or a task panic, can leave a run incomplete.
Cancellation and failed joins produce no successful-completion evidence; recovery of abandoned permits and eventual completion are not proved.

The toolchain update uses `IMap` and `ISet` to preserve the old potentially infinite specification domains.
The framework and runtime retain Verus's legacy mutable-reference postcondition attribute during this experiment.
See the [trust inventory](verus-tcb.md) for the exact async contracts and remaining assumptions.

### Comparison with the unverified runtime

The comparison uses the existing `scripts/verus-compare.sh` workload and both actual runtime implementations.
Both runners now retain one join handle per task and stop the throughput timer after all joins return.
Previously, the verified comparison used detached tasks and stopped its timer when task bodies finished, before final commit and publication.
The comparison now includes completed task lifecycles on both sides; worker shutdown remains outside the timed interval.
Latency samples still record task-body completion, before commit and successor notification.

The [recorded samples](../results/async-vs-unverified-2026-10-05.csv) use four workers, 200,000 requests, two objects per request, 10,000 objects, and seed 7.
Each runtime receives the same Poisson arrival schedule at 1,000,000 requests per second and the same calibrated work per task.
Five paired trials run on the same Xeon Platinum 8175M VM, with each process restricted to CPUs 0–4.
The work-duration order alternates between trials; within each configuration, the verified runtime runs first.
Latency sampling records one task in 100.

| Work (µs) | Distribution | Unverified req/s | Async draft req/s | Throughput gap | Unverified p99 (ms) | Async draft p99 (ms) |
|---:|---|---:|---:|---:|---:|---:|
| 0 | uniform | 364,250 | 168,658 | -53.7% | 307.2 | 895.4 |
| 0 | zipf-0.90 | 366,408 | 175,078 | -52.2% | 303.7 | 855.1 |
| 10 | uniform | 336,384 | 150,460 | -55.3% | 390.1 | 1,008.8 |
| 10 | zipf-0.90 | 289,339 | 156,684 | -45.8% | 445.4 | 980.7 |

The table reports medians across five trials; the gap is `(async / unverified - 1) × 100%`.
The offered rate exceeds both runtimes' completed throughput, so the reported latency includes growing queues.
These are saturated-load samples, not steady-state latency guarantees.

Reproduce one pair with:

```bash
scripts/verus-compare.sh --help # Build the optimized comparison binary.
taskset -c 0-4 target/verus-bin/compare --workers 4 --requests 200000 \
  --objs-per-req 2 --obj-store-size 10000 --work-us 10 --rounds 1 \
  --seed 7 --rates 1000000 --dists uniform,zipf-0.9 --lat-stride 100
```

Repeat five times with `--work-us 0` and `--work-us 10`, alternating their order.
These samples compare complete implementations; they do not isolate proof overhead, because proofs are erased.
The unverified runtime uses Tokio's multithread scheduler; the draft retains the Crossbeam queue and worker-local executors required by the Verus limitation.
Future boxing, notification handling, controller operations, and joinable panic transport can all affect the gap.
Task bodies return no store updates in this benchmark.
