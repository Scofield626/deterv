# Design

We present a framework for verifying deterministic execution of concurrent tasks.
Given a reference total order over tasks (as required by deterministic databases, state-machine replication, and blockchain execution engines), the framework proves that completed runs return the sequential results and stored values regardless of the runtime schedule.
This equality depends on the assumptions in [task-semantics.md](task-semantics.md).
The core abstraction is a Hoare-style boundary contract at the commit point, which decomposes the global determinism goal into independent per-object properties and connects them via refinement to a sequential reference execution.
We describe the design using Verus pseudocode.
The abstract presentation retains write/version terminology; the current runtime advances a version for every declared accessor, including readers.
The key results are tool-agnostic and rely only on Hoare logic, ghost variables, and quantifiers (PoWER).

## Overview

The design has three layers.
The *framework layer* (§Ghost State and Boundary Contract, §Refinement) defines the per-object ghost mechanism, the commit contract that workers invoke, and the refinement theorem connecting concurrent commits to sequential execution.
The *store-integrated exec API* (§Store-Integrated Exec API) unifies the trusted runtime effect (writing to a user-provided store) with the verified ghost advancement in a single call, using a checked task store interface and explicit restrictions on captured references to shared store state.
An example implementation (§Example: Pessimistic Verified Runtime) instantiates these layers as a pessimistic, signal-based concurrent runtime verified end-to-end in Verus.

## Shared local and remote runtime interface

`verified_rt/deterrt.rs` defines `DeterRt`. The backend allocates dependencies;
the shared worker waits for them, runs the task, commits, and publishes its successors.
This PR establishes the implementation boundary. Distributed coordinator refinement
and a cluster-wide completion theorem are follow-up work.

The executable API, omitting Verus specifications, is:

```rust,ignore
trait DeterRtModel<S: CommitStore>: Sized {
    type Request;
    // Specification views: wf, store_view, auth_ids, task_id, accepts.
}

trait DeterRt<S: CommitStore>: DeterRtModel<S> {
    fn prepare(&mut self, spec: TaskSpec, request: Self::Request)
        -> Option<PreparedTask<S>>;
}

// A prepared task owns its predecessor and successor endpoints.
impl<S: CommitStore + 'static> PreparedTask<S> {
    fn spawn<T: Task<S::Value> + Send + 'static>(self, pool: &TrustedPool, task: T)
        -> TaskHandle<S, T>
    where T::Output: Send + 'static;
}
```

`deterrt::spawn(&mut backend, pool, spec, request, task)` combines those two calls
for any backend. It is an ordinary generic function: the pinned Verus version
crashes on the equivalent generic default trait method. `spawn_detached` is also
available on `PreparedTask`; a joinable `TaskHandle` has `join`.

| Backend | Request | Allocation |
|---|---|---|
| `Local<S>` | `VTaskId` from `next_task_id` | Register in the local controller's ordered history; claim predecessor cells and allocate successors. |
| `Proxy<S>` | `Forwarded { task_id, hints, initial }` | Claim cells in this proxy's slot table; request non-initial inputs from the indicated proxies. |

`Runtime<S, T>` owns a `Local<S>` and retains the existing `spawn`, detached
submission, and `finish` APIs. Its registration path calls `Local::prepare`
directly to retain that implementation's stronger history postcondition.
`Proxy::run` delegates to the generic submission function and preserves its
existing return type. Both submit exactly the same worker. Tasks remain generic
per submission; the backend is not tied to one task or output type.

The sequential dispatcher/coordinator supplies the assigned `TaskSpec`.
`prepare(&mut self, ...)` serializes allocation at each backend, while the
resulting owned task can execute concurrently. This interface does not choose a
global order or assign distributed versions. It uses the existing per-object
successor `v + 1` throughout, including read-only accesses, and rejects version
overflow through `TaskSpec` validation. There is no version-policy type parameter.
Remora's transaction-wide `max(inputs) + 1` labels are not interpreted as these
dense per-object ordinals; wiring that coordinator requires normalizing its plans
or extending the version contract.

### Why the allocation boundary

This follows the useful separation in Timely Dataflow's
[`Allocate`](https://github.com/TimelyDataflow/timely-dataflow/blob/5d82cb0bd4e43a6a47c59383fb2475e6842c0a57/communication/src/allocator/mod.rs).
Its [thread allocator](https://github.com/TimelyDataflow/timely-dataflow/blob/5d82cb0bd4e43a6a47c59383fb2475e6842c0a57/communication/src/allocator/thread.rs)
uses local queues;
the [process allocator](https://github.com/TimelyDataflow/timely-dataflow/blob/5d82cb0bd4e43a6a47c59383fb2475e6842c0a57/communication/src/allocator/process.rs)
adds channels between threads;
the [TCP allocator](https://github.com/TimelyDataflow/timely-dataflow/blob/5d82cb0bd4e43a6a47c59383fb2475e6842c0a57/communication/src/allocator/zero_copy/allocator.rs)
composes local allocation with serialized remote channels. Operators use the
allocated endpoints independently of those transport choices.

For DeterV the corresponding endpoint owns an exact version's capability, rather
than an arbitrary message stream. Remote replies install the fetched value and
publish the local cell before the common worker can take it. A same-proxy edge
uses the same local cell directly. Transport delivery stays on `Proxy`, outside
the execution trait, so local callers do not implement message handlers.

`DeterRtModel` supplies the admission specification, not a new global state
machine. `prepare` binds its result to the requested task, versions, store, and
authorities. `PreparedTask` bundles the existing worker arguments and capabilities;
it adds no second execution algorithm. This is the point at which later model
refinement can connect each backend without duplicating task execution.

### Failure and transport scope

`None` means allocation stopped. The proxy retains the existing behavior:
reserved task IDs and already-claimed capabilities can stop allocation, and
earlier claims are not rolled back. Dropping a prepared task also abandons its
claimed capabilities. Neither outcome is a retry or cancellation protocol.
The local implementation succeeds for requests satisfying its registration
precondition. Dropping a spawned handle detaches its worker.

The remote implementation here is the existing `distributed/proxy` backend over
`RemoteSlot` and `Link`, with independently held stores. `Link` currently uses
in-process channels. This does not wire the separate unverified Remora TCP engine
into the trait or add serialization, duplicate-delivery, crash recovery, or
distributed termination guarantees. The integration test submits the same chain
through both backends; remote placement `A -> B -> A -> A` exercises transfers in
both directions and a same-proxy dependency, with consumers submitted first.

## Per-Object Local Reasoning

The central design decision is to represent each dependency as a versioned key `(O, v)` naming one object at one version.
Because each key names a single object, the dependency chain for each object is entirely independent: writers to object O form a version-ordered chain, and tasks that share no common objects have no dependency between them.
This decomposes the global determinism goal into independent per-object properties.
If object O has N writers in the reference order and each writer advances O's committed version by one, the final committed version equals `initial + N`, which is exactly the version produced by the last writer to O in the reference log.

This decomposition is the enabling decision for everything that follows: the ghost state stores one version per object (not per task or per key), the boundary contract reasons about one object at a time, the refinement proof lifts per-object equality to global equality, and, critically, the ghost mechanism splits authority per object so that workers commit independently with no shared mutable access.

## Ghost State and Boundary Contract

### Specification target

The runtime's final theorem compares the run's results and stored values with sequential execution of the registration log.
The pessimistic `Runtime::finish` also proves that every logged task completed.
Workers advance distributed object authorities.
The controller's registration map records expected future versions and is separate from committed state.

### Per-object authority

Because dependency chains are independent per object, the ghost authority can be split per object as well.
The split follows a two-part pattern, adapted from PoWER's per-key authority design.

The first part is the *authority*: each object holds an `ObjectVersion::authority` token inside an `AtomicInvariant`.
This is the single source of truth for that object's committed version.
The verified `ObjectVersion` protocol in `framework/gsm.rs` generates this token and its matching permit token.
`AuthorityId` names the protocol's `InstanceId`, which connects both tokens to the same object authority.
The invariant makes the authority accessible from any thread, while the `AtomicInvariant` protocol ensures that only one thread can open it at a time.

```rust
tracked struct ObjVersionInner {
    tracked instance: ObjectVersion::Instance,
    tracked auth: ObjectVersion::authority,
}
type ObjInvariant = AtomicInvariant<(ObjId, AuthorityId), ObjVersionInner, ObjVersionPred>;
```

The second part is the *permit*: each task carries one `Permit` per accessed object, containing an `ObjectVersion::permit` token.
The protocol invariant requires this token's version to equal the authority's version.
A permit is a claim that says "I know this object is at version V, and I am authorized to advance it."
The permit can only be used when its version matches the authority, and using it advances both to the next version atomically.

```rust
tracked struct Permit {
    ghost obj: ObjId,
    ghost auth_id: AuthorityId,
    tracked token: ObjectVersion::permit,
}
```

Permits are linear: Verus's `tracked` mode enforces affine ownership at compile time, so passing a permit by value into a function statically prevents any subsequent use.
This rules out double-advancement by the type system rather than by a runtime check.

### Per-object commit: the mechanism

The boundary operation that workers invoke is `commit_one`: it opens the invariant and invokes `ObjectVersion::advance` with both tokens.
The transition advances both versions by one and requires that the version does not overflow.
Because each object's invariant is independent, workers writing disjoint objects call `commit_one` concurrently with no shared mutable access.

```rust
fn commit_one(
    Tracked(inv): Tracked<&ObjInvariant>,
    Tracked(permit): Tracked<Permit>,
) -> (result: Tracked<Permit>)
    requires permit.wf(), permit.obj == inv.constant().0,
             permit.version().value < u64::MAX,
    ensures  result@.version() == permit.version() + 1,
```

A task accessing N objects calls `commit_one` N times, once per accessed object.
Each call advances the version required by the next accessor, including read-only accesses.
This creates a sequential inductive chain per object: the proof proceeds by induction over the reference total order despite concurrent execution.
Monotonicity (versions only increase) guarantees that a resolved dependency remains resolved, so a satisfied precondition cannot be invalidated by concurrent steps.

### Ordering obligation: the task permit

The per-object mechanism (`commit_one`) is intentionally minimal: it advances versions whenever the permit matches the authority, but it says nothing about whether the task has the *right* to commit at this point in the execution.
Consider a task that reads object A and writes object B.
The `commit_one` call for B only checks B's permit version; nothing in that call verifies that A's writer has already committed.
The runtime discharges this ordering obligation by acquiring the exact predecessor permit for every object in the task's declared access set.
Registration binds those permits to the reference-prefix versions and the run's object authorities.
The worker holds the full set through task execution, physical application, and all version advances.
It then publishes successor permits and constructs completion evidence.
There is no separate `TaskPermit` type in the implementation.

## Refinement

`commit_one` invokes the generated transition with the actual authority and permit tokens.
This establishes per-object transitions, not one atomic whole-task step or a global runtime execution trace.

`VdcState::wf` keeps each registered object's version at `INITIAL_VERSION` plus its access count in the registration log.
There is no additional `DepState` representation or identity abstraction.

Versions count every declared access, including read-only accesses.
They do not by themselves establish stored-value equality.
`lemma_serial_values` proves it by induction over log positions, under the faithful-storage contract of `StoreHandle::apply`; see the [pessimistic value refinement](task-semantics.md#pessimistic-value-refinement).
It discharges the premises of `lemma_task_value_refinement` from each joined worker's proof.
Cross-object dependencies enter through each task's complete declared input map.

## Store-Integrated Exec API

Both pessimistic and optimistic schemes share a common structure: each task has an *effects boundary*, the moment the system commits to producing externally visible state changes and unblocks successor tasks.
At this boundary, ordering constraints must hold.
Writes to shared store state need not form an atomic batch: compliant successors cannot observe a partial batch because the worker retains all permits until application finishes.
This maps naturally to a Hoare-style contract: the precondition encodes the ordering facts that must already hold (predecessor dependencies resolved in pessimistic systems, snapshot still valid in optimistic ones), and the postcondition commits the task's effects and resolves successor dependency slots, establishing the preconditions of downstream tasks.

The store-integrated exec API makes this contract concrete.
It expresses the effects boundary as a single callable `exec fn`, `commit_effects`, whose Hoare-style pre/postconditions are machine-checked by Verus.
Because the contract shape is mechanism-agnostic (pessimistic waiting and optimistic validation are both just ways to satisfy the same precondition), a single API serves both designs.
The framework verifies that the store is called in dependency-consistent order (each returned write batch applied before advancing permits) but does not verify the store's implementation, making it usable with different representations of shared store state.

### Store handle and task interface

The shared store state is the concrete mapping from object IDs to their current values.
The user implements `CommitStore::store_read` and `CommitStore::store_apply` to read and update this state.

`TaskStore` gives each task access to shared store state limited by that task’s declared access set.
`CommitStore` provides the underlying read/write operations, without knowing which task is calling or what it may access.

For example, suppose a task declares access only to object `A`:

| Interface given to the task | What happens |
|---|---|
| `&impl CommitStore` | It can call `store_read(B)` or `store_apply(...)` directly. |
| `&mut TaskStore` | Reading `B` is rejected, and no write method is exposed. |

A `StoreHandle` wrapper, parameterized by a typestate marker, keeps the store in a private field.
Tasks borrow a `TaskStore` view that checks reads against the declared access list:

```rust
struct ReadWrite;  // marker: framework can read and write
struct Optimistic;  // marker: optimistic epochs; callers read or clear; only the runtime writes values

struct StoreHandle<S, Mode> { inner: S }

struct TaskStore<'a, S: CommitStore> {
    store: &'a StoreHandle<S, ReadWrite>,
    access: &'a Vec<(ObjId, SeqNum)>,
    permits: Tracked<&'a Seq<Permit>>, // held for each declared object
}

impl<'a, S: CommitStore> TaskView<S::Value> for TaskStore<'a, S> {
    fn get(&mut self, obj: ObjId) -> Option<S::Value>; // checks declared access; returns state().get(obj)
    // No apply method: the task returns writes as data
}

impl<S: CommitStore> StoreHandle<S, ReadWrite> {
    pub(super) fn apply(&self, task_id: u64, writes: &Vec<(ObjId, S::Value)>,
        permits: Tracked<&PermitList>)
        -> Tracked<StoreWitness<S::Value>>;
    fn read(&self, obj: &ObjId) -> Option<S::Value>;
    fn read_held(&self, obj: &ObjId, permit: Tracked<&Permit>) -> Option<S::Value>;
    fn update_with_fetched(&self, obj: ObjId, value: S::Value, authority: Tracked<&ObjInvariant>,
        permit: Tracked<&Permit>); // a value fetched from another instance
    fn instance(&self, store: S) -> Self; // another instance: same value_at, holds nothing until updated
    // another instance with a `new` instance's bytes: same value_at, holds initial versions under auth_ids
    fn genesis(&self, store: S, auth_ids: Ghost<IMap<ObjId, AuthorityId>>) -> Self;
}
```

`read_held` and `apply` require that the store `holds` the permit's version; the instance wrapped with `new` holds every initial version, and one wrapped with `genesis` holds each object's under its authority in `auth_ids`.
A task reads only through the `TaskView` it is given, which exposes reads but no `apply` method.
The worker constructs this borrowed view and invokes the task; the former `ReadOnly` cast and trusted wrapper have been removed.
`TaskStore::get` rejects undeclared reads before reading shared store state through `StoreHandle`.
These restrictions cover the supplied interface; access through captured references to shared store state or external writers remains excluded by the [task contract](task-semantics.md).

### Pure computation and the linking precondition

The task interface enables a clean task model.
A task implements `Task<Value>`, whose `run<View: TaskView<Value>>(&self, &mut View) -> (Output, Vec<(ObjId, Value)>)` reads from the view and returns its writes as data.
Its postcondition states that the output is the `semantics` of the view's state, so one task type serves both runtimes.
Under the task contract's determinism and no-bypass assumptions, the returned write vector is the only channel for effects.
`writes_within_access` checks the linking precondition, `objs_of(writes@).subset_of(permits.objs())`, before commit: every written object must have an acquired permit.
The write set may be a strict subset of the access set, including empty for a read-only task; all permits still advance.

### Commit entry point

The commit boundary is an `exec fn` that performs two actions in a single call: apply the task's writes to the store (runtime, trusted), and advance per-object permits (verified).

```rust
fn commit_effects<S: CommitStore>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(invariants): Tracked<&Seq<Arc<ObjInvariant>>>,
    permits: PermitList,
) -> (result: CommittedEffects<S::Value>)
    requires permits.wf(), permits.no_overflow(),
             objs_of(writes@).subset_of(permits.objs()),
             permits_match_invariants(*invariants, permits),
    ensures  result.permits().advanced_from(permits),
             result.matches(store.id(), task_id, writes@),
{
    let witness = store.apply(task_id, writes, Tracked(&permits)); // trusted
    let advanced = commit_effects_ghost(Tracked(invariants), permits);
    CommittedEffects { permits: advanced, witness }
}
```

`PermitList::advanced_from` preserves permit order, object and authority identities, and advances every version by one.
`CommittedEffects` keeps the advanced permits together with their application witness until the caller checks the intended store, task, and ordered writes.
The witness records the input permits borrowed during application, so evidence from another authority or version cannot justify release.
Its value guarantee covers uniquely keyed writes; `apply` also states each held object's value at its next version, which the final value proof uses.
The full witness postcondition is in [commit.rs](../framework/commit.rs).

The `CommitStore` implementation remains independent of permits; the trusted `StoreHandle::apply` call records the application context.
The entire proof structure is *purely additive*: all ghost state (`Tracked<>`, permits, `ObjInvariant`) is erased at runtime via Verus's `Tracked<T> = PhantomData<T>` semantics, so the exec code path is identical to a non-verified runtime.
Ghost proofs are erased, but access validation has runtime cost: each read scans the declared access list, and write validation scans it once per returned write.

## Example: Pessimistic Verified Runtime

We instantiate the framework as a pessimistic, signal-based concurrent runtime whose protocol and dispatcher refinement are checked by Verus.
The coordinator processes tasks in reference order (sequential spawn); workers execute concurrently.

### Authority transfer via token state machines

A pessimistic runtime must hand each object's permit from one writer to the next.
We present this transfer as an instance of Verus's *token state machine* pattern (`tokenized_state_machine!`): each `(obj, seq)` slot carries its own one-shot SM whose lifecycle `Pending → Ready → Taken` matches the permit's own publish/take lifecycle, and whose transitions consume exactly the capabilities the runtime exchanges.

```rust
tokenized_state_machine! { AuthorityProtocol {
    field phase: Phase,                      // Pending | Ready | Taken
    field authority: Option<Permit>,    // stored while phase == Ready
    field publish_cap: Option<()>,           // one-shot capability for publisher
    field take_cap: Option<bool>,            // one-shot capability for successor; begin_wait clears the flag

    transition!{ publish(p: Permit) { /* Pending → Ready, store p */ } }
    transition!{ take() -> Permit    { /* Ready → Taken, yield authority */ } }
}}
```

The alignment between SM lifecycle and permit lifecycle is the design's leverage point.
Each transition fires at most once because `publish_cap` and `take_cap` are linear tokens consumed on use, and the SM invariants, derived mechanically from the transition definitions, tie the stored `authority` to the slot's `(obj, seq, auth_id)` whenever the slot is `Ready`.
A successor therefore withdraws the exact `Permit` that the predecessor deposited, never a reconstruction, so no trusted step bridges wait-and-commit at the task boundary.
Per-slot SM instances compose with the per-object ghost authority of §Ghost State and Boundary Contract through the `auth_id` field: a taken permit is immediately proof-ready for `commit_one`, and the runtime's `wait_and_take → commit_effects → publish_permit` sequence realizes one step of the authority chain without any intermediate lemma.

**Reusability boundary.**
All pessimistic runtimes share the same permit-passing shape (become eligible for `(obj, seq)`, take the permit, cross the commit boundary, publish the advanced permit for `(obj, seq + 1)`), so the authority-transfer SM stays constant across runtime variants that differ only in how they compute dependencies or index slots.
Optimistic runtimes become eligible by snapshot validation rather than slot waiting.
The optimistic validator commits with exclusive storage ownership, so it needs neither this per-slot SM nor permits.

**Lifecycle.**
Each task follows a fixed sequence: the coordinator registers the task in a dependency controller (tracking per-object versions), registers authority cells and their one-shot capabilities, and submits the task to a thread pool.
The worker awaits one-shot notifications from predecessor tasks, executes a pure-computation body that reads from the store and returns write data, calls `commit_effects` (applying writes and advancing permits), and signals successor tasks.
Each worker polls its tasks on a local Tokio executor because Verus cannot check `Send` bounds on these futures.
Task bodies and joins remain synchronous; dependency waits yield the worker.
Explicit shutdown drains queued and detached tasks.
`Runtime` bundles the pool, the store, the controller, its proof state, the authorities, and one handle per spawned task, which holds the task; callers see `wf()`, `tasks()`, the history `state()`, and the store `store_view()`.
Both spawn methods share registration and worker construction in `spawn_task_impl`.
Its private `detached` flag selects pool submission with or without a result channel.
`Authorities` holds shared authority handles; spawning borrows it without mutation.
The worker receives the task's `TaskCells` and its tracked authority handles, both in task order.

```rust
// Coordinator (sequential, defines the reference order)
fn Runtime::spawn(&mut self, task_spec, task_id, task: T)
{
    let handle = match spawn_task_impl(&self.pool, self.store.clone(), &mut self.vdc,
        task_spec, task_id, Tracked(self.state.borrow_mut()),
        Tracked(self.authorities.borrow()), task, false) {
        Spawned::Joinable(handle) => handle,
        Spawned::Detached(_) => unreached(),
    };
    self.handles.push(handle);                             // `finish` joins it in log order
}

// Worker (concurrent, parallel execution)
async fn run_registered_task(store, task_id, obj_versions, cells, authority_handles, body)
{
    let Tracked(authority_handles) = authority_handles;
    let permits = wait_and_take_prior_permits(cells).await; // exact published permits
    let mut view = TaskStore::new(&store, &obj_versions);
    let (value, writes) = body.run(&mut view);
    if !writes_within_access(&writes, &obj_versions) { reject_access(); }
    let committed = commit_effects(&store, task_id, &writes,
        Tracked(&authority_handles), permits);              // store + ghost commit
    publish_successor_permits(cells, committed,
        Ghost(store.id()), Ghost(task_id), Ghost(writes@));
    value
}
```

Verus verifies the registration result's cell and capability alignment before the worker consumes it.
Registration removes each predecessor entry when transferring it to its consumer; task-owned `Arc`s keep the cell alive.
The worker returns `TaskCompletion` only after publishing successors.
Only `publish_successor_cells` can construct `TaskCompletion`; it consumes matching application evidence and retains the task ID.
Task handles remain independent of the value type.
Each join in `Runtime::finish` records this evidence in the controller state.

**Ghost state at each phase.**
At registration, the coordinator computes the prior and next authority slots and returns the matching `AuthorityCell`s plus their one-shot SM tokens.
Setup retains initial permissions in tracked coordinator state; first registration transfers them directly to the task without notifications.
Later accessors wait for predecessor publication through authority cells.
At commit, each object's permit is advanced through its `ObjInvariant` via `commit_one`, and the store receives a single batched `apply` call.

**Progress.**
The framework guarantees safety (if all tasks commit, the result is deterministic) but not liveness (every task eventually commits), which depends on the runtime.
For the pessimistic runtime, progress follows from a structural argument: dependencies only point backward in the reference total order, so the wait graph is acyclic by construction.
A task waits only on signals from predecessors that are strictly earlier in the reference order; those predecessors in turn wait only on their own earlier predecessors.
No cycle is possible, but progress also requires that tasks complete successfully: a rejected or panicking task may hold permits and strand successors.
Closing prevents registration without waiting for workers.
Verus checks the receipts and producer-first joins that this argument uses; [verus-tcb.md](verus-tcb.md#pessimistic-liveness-assumptions) lists the remaining assumptions and the written step.

**Trust surface.**
The verification boundary separates four layers: (1) the framework contract and refinement theorem (fully verified), (2) the pessimistic authority-cell protocol (fully verified), (3) the per-object concurrent commit mechanism (fully verified), and (4) the exec substrate (thread pool, async notifications, and store), which is trusted.
The trusted substrate consists of `external_body` wrappers around standard concurrency primitives (`std::thread`, `crossbeam-channel`, Tokio) and the user-provided `CommitStore`.
Controller registration verifies its standard-library map operations against vstd's collection specifications and assumes the `ObjId` key model.
The authority cell's atomic ready bit owns the phase token; notification only wakes a consumer and cannot create a permit or a capability.
This follows the standard Verus systems pattern: verify the ghost protocol end-to-end, trust the OS and concurrency substrate.
See [verus-tcb.md](verus-tcb.md) for the current trusted-code inventory.

**Verification chain.**
The runtime proof connects registration, worker execution, and completion:

```
Registration history
    └─ reference-prefix versions and per-object access counts

Worker acquires every predecessor permit
    ├─ invokes the task and validates returned write keys
    ├─ store.apply(task_id, writes)                     ← trusted storage
    ├─ commit_one for each object                      ← ObjectVersion::advance
    └─ publishes successor permits, returns completion evidence

Successful joins, each delivering its worker's `committed` proof
    └─ lemma_serial_values
         ├─ lemma_log_values: values after each log prefix == values_after(its outputs)
         └─ lemma_task_value_refinement
              └─ results and stored values == sequential_outputs in log order
```

The final proof uses the workers' proofs and registration counts; it does not construct a global execution trace.
Reads and writes to shared store state and concurrency substrate contracts remain trusted; the task execution is checked.
Final value equality also rests on the [task and storage assumptions](task-semantics.md); Verus checks the induction from them.
