# DeterRt lifecycle prototype

A standalone Rust crate for the common lifecycle of pessimistic deterministic
execution: the `DeterRt` trait, a local and a remote implementation, and the
payload-free VDP interface they differ in. The remote implementation follows
Remora's primary and proxy. There are no model traits, ghost state, Verus
changes, or connections to the existing runtimes.

Two traits list the steps of one task, in order. `DeterRt<T>` is the runtime as
its caller sees it, and names the `Worker` type it sends tasks to:

| Step | Method | Trait | Written by |
|---|---|---|---|
| 1 | `assign_versions` | `DeterRt` | each backend, by calling its planner |
| 2 | `send` | `DeterRt` | each backend |
| 1, 2 | `dispatch` | `DeterRt` | the trait |
| 3 | `await_deps` | `Worker` | the trait |
| 4 | `run` | `Worker` | the trait |
| 5 | `signal` | `Worker` | the trait |
| 3 to 5 | `run_task` | `Worker` | the trait |
| 6 | `join` | `DeterRt` | the trait |

**The order is in the types.** A task's plan is a `TaskPlanStaged<Stage>`,
and moves through the stages `Assigned`, `Sent`, `Ready`, `Committed`. Each step
takes the plan at one stage and returns it at the next, and a plan cannot be
copied. So `run` before `await_deps`, `signal` before `run`, a send without an
assignment, or any step twice does not compile. Only the crate can build a plan
or advance its stage, so an implementation outside it cannot replace steps 3 to
5 with its own.

**Log order.** `dispatch` assigns versions and sends in one call, so tasks are
sent in the order of `dispatch` calls. A caller that uses the two steps by hand
and sends a later plan before an earlier one gets a panic from `send`.

A backend chooses two things:

- `DeterRt::send`, how a task reaches its worker and where it runs: `Local`
  spawns it; `Remote` puts it with its plan on the worker's task queue, and the
  worker records the plan's sources, spawns it, and returns the completion. All
  workers share one Tokio runtime;
- `Worker::Vdp`, how an input becomes ready at a worker.

Both backends use the same worker type, `Node`: one address space with a store
and a VDP. Every worker runs a task through `run_task`:

- `await_deps` starts `wait` for every input version, then awaits them all;
- `run` reads every input, runs the body on them, and commits every declared
  object at its output version;
- `signal` calls `signal` for each output version.

## Interfaces

- [DeterRt and Worker](src/lib.rs): the two traits, with every step of the lifecycle.
- [Task types](src/task.rs): `DeterTask` and its read view, the `TaskPlan` the
  planner fixes, its staged form `TaskPlanStaged`, and what `dispatch` and
  `join` return.
- [Planner](src/planner.rs): log positions and versions, for both backends.
- [Placement](src/placement.rs): for `Remote` only, each task's worker and each
  input's source.
- [VersionedDependencyPassing](src/vdp.rs): only `wait(d)` and `signal(d)`.
  No object value or serialized payload crosses this interface.
- [CommitStore](src/store.rs): each object's value with its version. `read`
  returns both and `commit` stores both. A task execution and a transfer use the
  same two operations. `MemoryStore` implements it.

Async steps return `impl Future` without an async-trait dependency. Each backend
spawns `run_task` with its own VDP type, so the futures need not be `Send` in
general.

## Same semantics, different placement

Both backends use one planner and one `run_task`; `send` and the VDP differ.

| | Local | Remote |
|---|---|---|
| Planner | Log position and versions | The same, then a worker chosen by `Placement` |
| Worker | One store | One independent store per worker |
| `dispatch` | Spawn the task | Send the task and its plan to the worker, which spawns it |
| `wait` | Local notification | Request the input if another worker produces it, then wait locally |
| Transfer | Unnecessary | Wait at source, read and send a copy, commit at destination, signal destination |

A worker is a store and its readiness, not an executor thread. The local runtime
has one worker; remote worker IDs are store indices.

**Versions.** Objects are not declared up front. The planner starts an object at
`INITIAL_VERSION` (2) on its first access and assigns each access the input
version `v` and the output version `v + 1`. Every declared access advances once,
including readers. Versions are per object, not transaction-wide maxima. A task
that declares an object twice is rejected and takes no log position.

**Placement.** `Placement::MostInputs` picks the worker that produced the most of
the task's inputs and breaks ties round robin; a task with no inputs goes to
worker 0. `Placement::RoundRobin` takes turns. Each dependency in the plan names the worker that produced its input,
unless that is the task's own worker.

**Stores.** Every worker's store starts with the same objects at the initial
version, so the initial version is ready everywhere and is never waited for or
fetched. An object never committed is absent at the initial version. Before the
body runs, the worker checks that its store holds every input at its assigned
version. If not, the task fails with `MissingInput`: the body does not run,
nothing is committed, and its successors are signaled. A successor on the same
worker fails the same check; a successor on another worker waits forever,
because the source's Fetch finds another version and sends nothing.
A body that returns a write to an undeclared object fails with
`UndeclaredAccess`: its writes are dropped, its inputs are committed unchanged at
their output versions, and its successors proceed. A read outside the footprint
panics. A completion carries the output and `new_state`, every declared object
as the task left it.

**Transfers.** Remote VDP wraps local VDP: `wait` requests an input that another
worker produces, then waits locally. The plan arrives with the dispatched task,
and the worker records its sources before spawning it. A task's inputs are
requested together. At the source, a Fetch waits locally, reads the object, and
sends a copy with Deliver; the source keeps its copy. It runs as its own task, so
it can wait for a producer that has not run yet. If the source holds another
version, it sends nothing and the requester stays waiting. At the destination, a
Deliver commits the object at its version and then signals locally, inside the
message loop. An absent object transfers as `None`. Producer completion alone
never makes another worker ready.

**Transport.** Each worker has a task queue from the dispatcher and a bounded
channel for transfers from other workers, as a Remora proxy has a primary
connection and proxy connections. Both are **in one process**: there is no TCP
and no serialization, and all workers share one Tokio runtime, so Remote timings
are not comparable to Remora's. The task queue is unbounded because `dispatch`
does not wait.

A worker is started by one function, `serve`, from its store and its channel
ends, and every message is data. Remora's ported networking
(`distributed/unverified/networking`) connects such channel ends over TCP. Two
things would change to use it: a task message carries the oneshot sender its
completion returns on, and that layer takes bounded channels.

## Run

```sh
cargo test --manifest-path deterrt/Cargo.toml
cargo run --manifest-path deterrt/Cargo.toml --example chain
```

Use Rust 1.85 or later. The [example](examples/chain.rs) runs one generic caller
against both backends. Call `Remote::new` and `Local::dispatch` inside a Tokio
runtime. A `Remote<S, T>` runs one task type `T`: its task queues carry the task
itself, as a Remora primary sends a transaction.

This is a failure-free protocol prototype. Tasks must be deterministic, stores
must honor their contracts, and no external writer may bypass the runtime. VDP
expects exactly one signal and waiter per name at a worker. A panicking task does
not signal its successors; dependents can remain waiting. Join outstanding work
before dropping `Remote`, which stops its message handlers. There is no retry,
duplicate-message, recovery, or durability protocol.
