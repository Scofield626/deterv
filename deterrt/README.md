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
runtime.join(handle)           -> Completion
```

`register`, `dispatch`, `run_task`, and `join` are provided by `DeterRt<T>`. An
implementation supplies its workers and two types: `Store` and `Vdp`.
The planner owns the order and version assignment; it never waits for execution.
`dispatch` moves the assigned invocation into its selected worker's `run_task`,
and the caller retains only the handle. `run_task` is the same for every backend:

- `await_deps` calls `Vdp::wait` for each input version;
- `run` executes the body against a restricted read view, applies its writes, and
  advances every declared version;
- `signal` calls `Vdp::signal` for each successor version.

An assigned task is not cloneable and carries one immutable plan. A handle names
both the runtime instance and invocation, including tasks with no accesses.

## Interfaces

- [DeterRt](src/lib.rs): `Store`, `Vdp`, `workers`, and the provided lifecycle.
- [DeterTask and Worker](src/lifecycle.rs): declared accesses, task execution, and
  the three worker steps.
- [VersionedDependencyPassing](src/vdp.rs): only `wait(d)` and `signal(d)`.
  No object value or serialized payload crosses this interface.
- [Stores](src/store.rs): `CommitStore` reads and applies ordered writes;
  `TransferStore` additionally removes and installs values for remote execution.

Async trait operations return `impl Future + Send` so a generic worker can use
Tokio's executor without an async-trait dependency. Errors cover invalid
registration, wrong runtime/worker, undeclared writes, and worker task failure.

## Same semantics, different placement

Both backends use one planner and one `run_task`; only `Vdp` differs.

| | Local | Remote |
|---|---|---|
| Planner | Sequential registration | Same sequential registration |
| Worker | One store shared by executor threads | One independent store per worker |
| `Vdp::wait` | Local notification | Request the input if the planner placed its source elsewhere, then wait locally |
| `Vdp::signal` | Signal local successors | Signal local successors |
| Transfer | Unnecessary | Wait at source, remove value, deliver, install, signal destination |

A worker is a store/readiness domain, not an individual executor thread. The
local runtime has worker ID `0`; remote worker IDs are store indices. Initial
ownership is supplied when constructing the runtime, including absent objects.

Registration assigns each object's predecessor and successor `v + 1`, starting
at the repository's initial version `2`. Every declared access advances once,
including readers. Versions are per object, not transaction-wide maxima. A
failed registration leaves the planner unchanged. The task's complete footprint
is fixed at registration. A body that returns a write outside it fails with
`UndeclaredAccess`: none of its writes are applied, its versions still advance,
and its successors proceed. A read outside it panics.

Remote VDP wraps local VDP: `wait` requests an input whose source the planner
recorded as another worker, then waits locally. Inputs are requested one at a
time. Fetch handlers run independently so a request can wait for a future
producer without blocking incoming deliveries.
The source consumes readiness before removing state; the destination installs
state before signaling the same version. An absent value transfers as `None`.
Producer completion alone never makes another worker ready.

The remote prototype uses queued messages **between independent stores in one
process**. It exercises the remote protocol without adding a network framework
or wiring Remora TCP. Serialization and cross-process execution are later work.

## Run

```sh
cargo test --manifest-path deterrt/Cargo.toml
cargo run --manifest-path deterrt/Cargo.toml --example chain
```

The [example](examples/chain.rs) runs one generic caller against both backends.
Construct `Remote` and dispatch tasks inside a Tokio runtime.
Tests compare results across placements and reversed dispatch, exercise requests
before production and both notification orders, and cover absent objects, readers,
empty footprints, undeclared writes, and invalid invocations.

This is a failure-free protocol prototype. Tasks must be deterministic, stores
must honor their contracts, and no external writer may bypass the runtime. VDP
expects exactly one signal and waiter per name at a worker. Panics and dropped
assigned jobs do not signal successors; dependents can remain waiting. Join outstanding work before dropping `Remote`, which stops its message
handlers. There is no retry, duplicate-message, recovery, or durability protocol.
