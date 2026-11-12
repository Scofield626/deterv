# DeterRt lifecycle prototype

A standalone Rust crate for the common PES lifecycle: the `DeterRt` trait, a local
and a remote implementation, and the payload-free VDP interface they differ in.
There are no model traits, ghost state, Verus changes, or connections to the
existing runtimes.

```text
planner.register(task, worker) -> AssignedTask
runtime.dispatch(job)          -> TaskHandle
    worker path, run_task:
    await_deps -> run -> signal
handle.join()                  -> Completion
```

The planner owns the order, version assignment, and placement; it never waits for
execution and shares no state with the workers. `DeterRt<T>` has one required
method, `dispatch`, which sends the assigned task to its worker; the caller
retains only the handle. A backend chooses two things:

- how a task reaches its worker: `Local` spawns it on the executor threads;
  `Remote` sends it to the worker's inbox, and the worker spawns it on its own
  executor threads and returns the completion;
- how an input becomes ready at a worker: its VDP type.

Every worker then runs the task through the same private `run_task`, which no
backend can replace:

- `await_deps` starts `wait` for every input version, then awaits them all;
- `run` executes the body against a restricted read view and applies its writes;
- `signal` calls `signal` for each successor version.

An assigned task is not cloneable and carries one immutable plan. Dispatch it on
the runtime that was constructed with its planner; this is not checked.

## Interfaces

- [DeterRt](src/lib.rs): the trait and its one method, `dispatch`.
- [Task types](src/task.rs): `DeterTask` and its read view, the `TaskPlan` the
  planner fixes, and what `register`, `dispatch`, and `join` return.
- [Worker](src/lifecycle.rs): one store, one VDP instance, and the three worker steps.
- [VersionedDependencyPassing](src/vdp.rs): only `wait(d)` and `signal(d)`.
  No object value or serialized payload crosses this interface.
- [Stores](src/store.rs): `CommitStore` is what a task execution needs: read, and
  apply ordered writes. `TransferStore` extends it with remove and install, which
  only a transfer between workers calls. `MemoryStore` implements both.

Async trait operations return `impl Future + Send` so a generic worker can use
Tokio's executor without an async-trait dependency. Errors cover invalid
registration, undeclared writes, and worker task failure.

## Same semantics, different placement

Both backends use one planner and one `run_task`; `dispatch` and the VDP differ.

| | Local | Remote |
|---|---|---|
| Planner | Sequential registration | Same sequential registration |
| Worker | One store shared by executor threads | One independent store per worker |
| `dispatch` | Spawn on the executor threads | Send the task and its plan to the worker, which spawns it |
| `wait` | Local notification | Request the input if the planner placed its source elsewhere, then wait locally |
| `signal` | Signal local successors | Signal local successors |
| Transfer | Unnecessary | Wait at source, remove value, deliver, install, signal destination |

A worker is a store/readiness domain, not an individual executor thread. The
local runtime has worker ID `0`; remote worker IDs are store indices. Initial
ownership is supplied when constructing the runtime, including absent objects.

Registration assigns each object's predecessor and successor `v + 1`, starting
at the repository's initial version `2`. Every declared access advances once,
including readers. Versions are per object, not transaction-wide maxima. A
failed registration leaves the planner unchanged. The task's complete footprint
is fixed at registration. A body that returns a write outside it fails with
`UndeclaredAccess`: none of its writes are applied, and its successors proceed. A read outside it panics.

Remote VDP wraps local VDP: `wait` requests an input whose source the planner
recorded as another worker, then waits locally. Each dependency in a plan names
that source; the plan arrives with the dispatched task, and the worker records
its sources before spawning it. A task's inputs are requested together.

A transfer is one `handle` with two arms. The Fetch arm, at the source, waits
locally, removes the object, and sends Deliver. The Deliver arm, at the
destination, installs the object and then signals locally. Each message runs as
its own task, so a Fetch can wait for a producer that is not dispatched yet
without blocking incoming deliveries. An absent value transfers as `None`.
Producer completion alone never makes another worker ready.

The remote prototype uses queued messages **between independent stores in one
process**. It exercises the remote protocol without adding a network framework
or wiring Remora TCP. Serialization and cross-process execution are later work.
Values move without encoding and all workers share one Tokio runtime, so Remote
timings are not comparable to Remora's.

## Run

```sh
cargo test --manifest-path deterrt/Cargo.toml
cargo run --manifest-path deterrt/Cargo.toml --example chain
```

The [example](examples/chain.rs) runs one generic caller against both backends.
Construct `Remote` and dispatch tasks inside a Tokio runtime.
Tests compare results across placements and reversed dispatch, exercise requests
before production, inputs requested together, and both notification orders, and
cover absent objects, readers, empty footprints, undeclared writes, and invalid
registrations.

This is a failure-free protocol prototype. Tasks must be deterministic, stores
must honor their contracts, and no external writer may bypass the runtime. VDP
expects exactly one signal and waiter per name at a worker. Panics and dropped
assigned jobs do not signal successors; dependents can remain waiting. Join outstanding work before dropping `Remote`, which stops its message
handlers. There is no retry, duplicate-message, recovery, or durability protocol.
