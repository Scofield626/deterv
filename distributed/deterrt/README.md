# DeterRt lifecycle prototype

A standalone Rust crate for the common lifecycle of pessimistic deterministic
execution: the `DeterRt` trait, a local and a remote implementation, and the
payload-free VDP interface they differ in. The remote implementation uses the [Remora port](../remora/) for TCP
transport and worker addresses. DeterRt has its own planner and worker
lifecycle and is outside DeterV's Verus proofs.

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

**Order.** `dispatch` is steps 1 and 2 in order, and `run_task` is steps 3 to 5
in order; nothing else in the crate calls the steps. `dispatch` assigns versions
and sends in one call, so tasks are sent in the order of `dispatch` calls. A
caller that uses the two steps by hand and sends a later plan before an earlier
one, or one plan twice, gets a panic from `send`. Rust lets an implementation
replace a provided method, so the bodies of steps 3 to 6 are shared by
convention.

A backend chooses two things:

- `DeterRt::send`, how a task reaches its worker and where it runs: `Local`
  spawns it; `Remote` sends it with its plan over TCP to the worker, which
  spawns it and sends the completion back;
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
  planner fixes, and what `dispatch` and `join` return.
- [Planner](src/planner.rs): log positions and versions, for both backends.
- [Placement](src/placement.rs): for `Remote` only, each task's worker and each
  input's source.
- [VersionedDependencyPassing](src/vdp.rs): only `wait(d, source)` and `signal(d)`.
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
has one worker; remote worker IDs are indices in the `ProxyInfo` list that the
dispatcher and every worker are given.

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

**Transfers.** Remote VDP wraps local VDP. `wait` takes the dependency and, from
the plan, the worker that produces it if that is another worker; it requests
the input from that worker, then waits locally. A task's inputs are requested
together. At the source, a Fetch waits locally, reads the object, and
sends a copy with Deliver; the source keeps its copy. It runs as its own task, so
it can wait for a producer that has not run yet. If the source holds another
version, it sends nothing and the requester stays waiting. At the destination, a
Deliver commits the object at its version and then signals locally, inside the
message loop. An absent object transfers as `None`. Producer completion alone
never makes another worker ready.

**Transport.** Remote uses [Remora's networking code](../remora/networking/)
to send length-prefixed bincode frames over TCP.
As a Remora proxy, `Remote::serve` starts a worker with two servers, one at its
`listen_primary_address` for the dispatcher and one at its
`listen_proxy_address` for transfers, and connects to every other worker's proxy
address. `Remote::new` connects to each worker's primary address; on that one
connection it sends tasks and receives each task's output and new state under
its log position. The dispatcher keeps the plan, so plans travel one way. A
task, its value and output types must be serde types. `send` does not wait: its
queue to each worker is unbounded, and a caller bounds the tasks in flight by
joining them. A client retries its connection every second until the server
listens. Every connection sets `TCP_NODELAY`; a writer yields once before each
write so that messages queued meanwhile go out in the same syscall.

## Run

From the repository root, use the [pinned Rust toolchain](../../rust-toolchain.toml).

```sh
cargo test --locked --manifest-path distributed/deterrt/Cargo.toml
cargo run --locked --manifest-path distributed/deterrt/Cargo.toml --example chain
```

The tests start remote workers in the test process on
local addresses. The [example](examples/chain.rs) runs one generic caller
against both backends, with each remote worker in its own process. Call
`Remote::new`, `Remote::serve`, and `Local::dispatch` inside a Tokio runtime. A
`Remote<S, T>` runs one task type `T`: its connections carry the task itself, as
a Remora primary sends a transaction.

This is a failure-free protocol prototype. Tasks must be deterministic, stores
must honor their contracts, and no external writer may bypass the runtime. VDP
expects exactly one signal and waiter per name at a worker. A panicking task
completes with `TaskFailed` but does not signal its successors; dependents can
remain waiting. A closed connection is
not reopened. There is no retry, duplicate-message, recovery, or durability
protocol.
