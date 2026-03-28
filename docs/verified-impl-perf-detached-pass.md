# verified_rt Detached Perf Pass

> **Superseded (2026-03-24).** `spawn_task_verified_detached` has been
> removed along with the sequential spawn path. The concurrent path
> (`spawn_task_verified_concurrent`) is now the only spawn API.

Date: 2026-03-12

## Scope

This document records the first implementation pass from the `verified_rt`
performance review. The goal of this pass is to reduce obvious hot-path
runtime overhead without changing the proof story or expanding the semantic
trusted boundary.

Implemented in this pass:

- add a detached pool submission path with no per-task result channel
- add a detached verified-runtime spawn path for fire-and-forget scheduling
- switch the throughput benchmark to detached completion tracking on both
  `verified_rt` and `unverified_rt`
- remove runtime-only slot identity fields from `TrustedNotify`

Deferred from the original review:

- `parking_lot` migration for `TrustedNotify`
- any change to panic behavior on the joinable pool path

## Design Decisions

### 1. Split joinable and detached submission

`TrustedPool` now has two distinct execution paths:

- `submit`: keeps the existing `PoolHandle<T>` result channel and panic capture
- `submit_detached`: queues a `FnOnce()` directly with no result channel and no
  panic wrapper

This avoids weakening the semantics of the existing joinable API while letting
batch-style scheduling avoid per-task channel allocation.

### 2. Detached runtime API is explicit

`verified_rt` now exposes:

- `spawn_task_verified`: joinable path
- `spawn_task_verified_detached`: fire-and-forget path

The detached path still goes through the same verified registration boundary and
the same concrete worker structure:

`register -> wait -> cleanup -> body -> signal`

Only the pool submission/result-delivery policy changes.

### 3. Benchmark fairness

The throughput benchmark now measures detached completion on both runtimes.

It no longer stores one join handle per task. Instead:

- the unverified async path uses an async completion latch
- the verified mirror uses a blocking completion latch

In both cases, the hot-path per-task overhead is one atomic decrement and a
single final wakeup when the last task completes.

This keeps the benchmark aligned with the detached scheduling use case instead
of measuring join-handle allocation overhead.

### 4. `TrustedNotify` layout cleanup

`TrustedNotify` no longer stores `(ObjId, SeqNum)` as runtime fields. Those
values were only there to support the uninterpreted `slot()` spec function.

Because `TrustedNotify` is `external_body` and `slot()` is uninterpreted, the
proof contract remains:

- `new(obj, seq).slot() == (obj, seq)`

without forcing the runtime struct to carry those fields.

## TCB Impact

This pass stays within the existing trusted-substrate boundary.

What changed in trusted code:

- a new queueing wrapper in `verified_rt/pool.rs`
- a smaller runtime representation in `verified_rt/signal.rs`

What did not change:

- no new trusted bridge from waiting to `resolved(...)`
- no new proof-significant `external_body` semantics
- no reintroduction of async/Tokio into `verified_rt`

So the argument remains: we trust the pool/signal substrate, not the protocol
semantics.

## Deferred Work

### `parking_lot`

Still worth benchmarking, but it is not part of this pass. The current advice
is to measure the detached-path gains first, then decide whether the extra
trusted dependency is justified.

### Panic policy

Detached tasks currently skip `catch_unwind`, but the joinable path keeps it.
This is intentional.

Removing panic capture from the joinable path would change behavior: a panic
would kill a worker thread and permanently reduce pool capacity unless explicit
respawn logic were added. That is a separate design decision, not a pure
optimization.
