# DeterRt lifecycle prototype

A standalone Rust crate for the common PES lifecycle. It contains the trait,
local and remote implementations, and the VDP interface from
`versioned_dependency_passing_v4.pdf`. There are no model traits, ghost state,
Verus changes, or connections to the existing runtimes.

```text
planner.register(task, worker) -> AssignedTask
runtime.dispatch(job)         -> Handle
    worker path:
    acquire -> ReadyTask::execute -> commit -> publish
runtime.join(handle)          -> Completion
```

`register` is an associated function on `DeterRt<T>` taking `&mut Planner`.
The planner owns the order and version assignment; it never waits for execution.
`dispatch` moves the assigned invocation into its selected worker's execution
path. That path consumes the job in `acquire`. The caller retains only the handle.
`ReadyTask::execute()` invokes the original task against a restricted read view
and returns its output and validated writes for `commit`.

The stage types have private fields and are not cloneable. They carry the same
immutable plan through the whole lifecycle. A handle names both the runtime
instance and invocation, including tasks with no accesses. `Completion` is
constructed only after all successors have been published.

## Interfaces

- [DeterRt](src/lib.rs): `Planner`, `Worker`, `Store`, `Handle`, and the six
  lifecycle operations, using the requested names.
- [DeterTask and stages](src/lifecycle.rs): declared accesses, task execution,
  and owned `AssignedTask`, `ReadyTask`, `ExecutedTask`, and `CommittedTask`.
- [VersionedDependencyPassing](src/vdp.rs): only `wait(d)` and `signal(d)`.
  No object value or serialized payload crosses this interface.
- [Stores](src/store.rs): `CommitStore` reads and applies ordered writes;
  `TransferStore` additionally removes and installs values for remote execution.

Async trait operations return `impl Future + Send` so a generic worker can use
Tokio's executor without an async-trait dependency. Implementations use ordinary
`async fn`. Errors cover invalid registration, wrong runtime/worker, invalid
writes, and worker task failure; successful results retain the intended lifecycle.

## Same semantics, different placement

Both backends use one planner implementation and one execution path.

| | Local | Remote |
|---|---|---|
| Planner | Sequential registration | Same sequential registration |
| Worker | One store shared by executor threads | One independent store per worker |
| Input wait | Local VDP notification | Request remote source if needed, then wait locally |
| Publication | Signal local successors | Signal local successors |
| Transfer | Unnecessary | Wait at source, remove value, deliver, install, signal destination |

A worker is a store/readiness domain, not an individual executor thread. The
local runtime has worker ID `0`; remote worker IDs are store indices. Initial
ownership is supplied when constructing the runtime, including absent objects.

Registration assigns each object's predecessor and successor `v + 1`, starting
at the repository's initial version `2`. Every declared access advances once,
including readers. Versions are per object, not transaction-wide maxima. A
failed registration leaves the planner unchanged. The task's complete footprint
is fixed at registration, and reads/writes outside it are rejected before commit.

Remote VDP wraps local VDP: acquisition requests every input held at another
worker, then waits locally. Fetch handlers run independently
so a request can wait for a future producer without blocking incoming deliveries.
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
before production, verify commit-before-publication and both notification orders,
and cover absent objects, readers, empty footprints, and invalid invocations.

This is a failure-free protocol prototype. Tasks must be deterministic, stores
must honor their contracts, and no external writer may bypass the runtime. VDP
expects exactly one signal and waiter per name at a worker. Panics, canceled
stages, and dropped assigned jobs do not publish successors; dependents can remain
waiting. Join outstanding work before dropping `Remote`, which stops its message
handlers. There is no retry, duplicate-message, recovery, or durability protocol.
