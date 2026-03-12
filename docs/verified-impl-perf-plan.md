# verified_rt Performance Plan

Date: 2026-03-10

## Purpose

This document records the current static performance analysis for the verified
implementation in `verified_rt/`, relative to the unverified implementation in
`unverified_rt/`.

The goal is not to optimize proof source size. Most proof code is erased. The
goal is to identify executable hot-path overheads that remain in the compiled
runtime and to clarify which performance-oriented substrate changes are
acceptable under the project's TCB methodology.

This document should be read together with:

- `docs/verified_impl_plan.md`
- `docs/verified_rt_design.md`
- `docs/verified_rt_trust_reduction_plan.md`
- `docs/verus-tcb.md`
- `docs/verus-resource.md`

## Core Observation

The main performance gap between `verified_rt/` and `unverified_rt/` is not
"verification overhead" in the abstract. It is a small set of concrete runtime
choices:

- synchronous blocking workers instead of async tasks
- heavier blocking signal objects than `tokio::sync::Notify`
- joinable-path result channels and panic capture in the pool hot path
- quadratic `TaskSpec` validation for large write sets

By contrast, most of the visible proof machinery in:

- `verified_rt/lifecycle.rs`
- `verified_rt/signal_facts.rs`
- `verified_rt/vdc/vdc_linking.rs`
- much of `verified_rt/vdc/vdc_model.rs`

is erased and should not be treated as runtime cost.

## Completed Optimizations

### C1. Blocking signal instead of spin-wait (done)

`VerifiedNotify` now uses `Mutex<bool>` + `Condvar` instead of `AtomicBool`
spin-loop. Waiting threads park instead of burning CPU.

### C2. Batched + fused VDC registration (done)

`register_handles_primitive` computes slots and looks up handles in a single
pass under one lock acquisition. Previously, `compute_slots` allocated two
intermediate `Vec`s, then `get_prior_and_update_primitive` iterated them under
a second lock acquisition.

### C3. Slot metadata eliminated from exec bundle (done)

`VerifiedRtExecHandleBundle` now carries only `prior_handles` and
`next_handles`. The intermediate `prior_slots` / `next_slots` vectors are gone.
Ensures clauses use `prior_slot_seq` / `next_slot_seq` spec functions directly.

### C4. DashMap replaces RwLock<HashMap> in VDC (done)

`VerifiedVdc` now uses `dashmap::DashMap<(u64, u64), Arc<VerifiedNotify>>`
instead of `RwLock<HashMap<...>>`. Tasks touching different objects contend on
different shards (typically 64), matching `unverified_rt`'s `DashMap` usage.
`remove_prior_primitive` now calls `self.map.remove()` (per-shard lock) instead
of acquiring a global write lock. Verus resolves the `dashmap` crate via
`--extern` flags with rlibs compiled by the Verus-compatible rustc 1.91.0
toolchain (automated in `scripts/verus-check.sh`).

### C5. crossbeam-channel replaces std::sync::mpsc in pool (done)

`VerifiedPool` now uses `crossbeam_channel::unbounded()` for the work queue
and `crossbeam_channel::bounded(1)` for per-task result delivery. Since
`crossbeam_channel::Receiver` is `Clone`, workers call `rx.recv()` directly
without a `Mutex` wrapper. This eliminates the shared-mutex bottleneck on the
receive side. Verus resolves the `crossbeam_channel` crate via the same
`--extern` mechanism as `dashmap`.

### C6. `remove_prior` contention resolved by DashMap (done)

With DashMap, `remove_prior_primitive` no longer acquires a global write lock.
Each removal is a per-shard operation, so cleanup no longer serializes with
concurrent registrations on different objects.

### C7. Initial-version fast path in `run_registered_task` (done)

`run_registered_task` now checks `prior_handles.len() > 0` before calling
`remove_prior`. When all objects are at `INITIAL_VERSION`, no prior slots are
inserted into the VDC map by `register_handles_primitive`, so `prior_handles`
is empty and `remove_prior` would perform `n` no-op DashMap lookups. The fast
path skips the call entirely. The wait loop in `wait_on_prior_handles_untyped`
is already a no-op for empty `prior_handles`; this change eliminates the
cleanup overhead as well.

### C8. Detached pool submission path (done)

`VerifiedPool` now has a detached submission path with no per-task result
channel. The joinable `submit` API remains for callers that need `PoolHandle<T>`,
but batch scheduling can now use `submit_detached` and avoid one bounded
channel allocation per task.

### C9. Detached verified-runtime spawn path (done)

`verified_rt::task` now exposes `spawn_task_verified_detached`, which keeps the
same registration and worker lifecycle but submits onto the pool without a join
handle.

### C10. `VerifiedNotify` slot metadata removed from runtime layout (done)

`VerifiedNotify` no longer stores `(ObjId, SeqNum)` as runtime fields. Those
values remain part of the spec contract via the uninterpreted `slot()` function
and the constructor postcondition, but they no longer occupy runtime space.

## Remaining Findings

### 1. `TaskSpec` validation is quadratic

Current `verified_rt` behavior:

- `TaskSpec::try_new(...)` checks uniqueness with a nested scan (`O(n^2)`)

Current `unverified_rt` behavior:

- duplicate objects are filtered with a `HashSet` (`O(n)`)

Implication:

- large write sets will pay quadratic cost at the verified-runtime boundary

Status:

- an `O(n)` path using a trusted `HashSet` `external_body` was attempted
  but reverted because it introduces a trusted semantic adapter for a proof
  predicate (`unique_obj_ids`), which conflicts with the TCB boundary
- write sets are typically small (single digits) in practice, so the
  quadratic cost is unlikely to be a bottleneck
- a fully verified `O(n log n)` path (e.g., verified sort + scan) would be
  ideal but requires Verus-verified sort infrastructure that does not exist

### 2. `VerifiedNotify` is heavier than `tokio::sync::Notify`

Current `verified_rt` behavior:

- `VerifiedNotify` contains `Mutex<bool>` + `Condvar`
- slot identity is now spec-only, so runtime size no longer includes
  `ObjId` + `SeqNum`

Current `unverified_rt` behavior:

- `tokio::sync::Notify` is ~32 bytes (atomic + waker)

Implication:

- each signal slot allocates more memory in verified_rt
- for workloads with many objects and deep version chains, this adds up

Status:

- not directly actionable without changing the blocking primitive
- `parking_lot::Condvar` is smaller and faster but adds a dependency
- revisit only after benchmarking confirms this is a bottleneck

## Priority Order

Recommended implementation order for remaining items:

1. Build benchmarks to measure the current gap.
1. Revisit `TaskSpec` validation and `VerifiedNotify` size only if
   benchmarks show them as bottlenecks.

## TCB Guidance for Pool and Map Changes

### What is acceptable to trust

The local TCB methodology in `docs/verus-tcb.md` supports leaving platform and
library substrate trusted when the verified claim is about protocol semantics
and runtime refinement rather than about re-verifying the concurrency library
itself.

For `verified_rt/`, it is acceptable to trust:

- thread creation and scheduling
- blocking/wakeup primitives
- queue implementations
- lock implementations
- concurrent map implementations

as long as they are confined to a small exec shell and their wrappers do not
smuggle protocol semantics into the TCB.

In other words:

- trusting `Condvar`, `DashMap`, `crossbeam-channel`, or `parking_lot` as
  substrate is arguable
- trusting "this wait establishes `all_deps_resolved`" is not

This matches the current design rule:

- trust primitives, not protocol steps

### Why this is arguable

This repository's own notes already point in this direction:

- `docs/verus-resource.md` explicitly says not to try to verify channels or
  thread pools directly
- `docs/verus_wisdom.md` says Verus has no native thread-pool or channel
  verification story
- `docs/verus-tcb.md` shows multiple established projects trusting external
  substrate such as OS syscalls, crypto libraries, kube-rs, or hardware models

That places `verified_rt/` squarely in a pragmatic hybrid of:

- Strategy 2: verify the core, enforce the boundary with safe Rust
- Strategy 3: verify everything we wrote semantically, trust external libraries

The pool and concurrent map belong on the trusted-substrate side of that line.

### What is not acceptable

The verified implementation should not move back toward opaque semantic runtime
adapters.

Examples of changes that would weaken the claim:

- reintroducing a trusted wait-to-resolved bridge
- hiding the register -> wait -> execute -> signal path inside an opaque async
  adapter
- depending on undocumented fairness or ordering assumptions that are stronger
  than the wrapper contracts

### Should `verified_rt` use Tokio?

Probably not, if the goal is to preserve the current "verified implementation"
claim.

Reason:

- `unverified_rt/` already exists as the Tokio-based unverified implementation
- Verus still does not have a native async/await verification story
- once dependency waiting is expressed through opaque Tokio async execution, the
  runtime path becomes much harder to justify directly inside Verus

Using Tokio inside the trusted substrate would be acceptable only if Tokio were
strictly hidden behind a very narrow executor wrapper and the verified path did
not rely on Tokio-specific async waiting semantics. In practice, that is very
close to collapsing back into the `unverified_rt/` trust story.

So the stronger argument is:

- `verified_rt/` should stay synchronous/blocking in shape
- but it may adopt better trusted substrate choices inside that shape

Examples:

- blocking one-shot signal instead of spin-wait (done)
- crossbeam-channel MPMC queue inside the pool (done)
- DashMap concurrent map inside the VDC exec shell (done)

### Claim Language If We Upgrade the Substrate

If `verified_rt/` switches from:

- `RwLock<HashMap<...>>` to `DashMap` or sharded locks
- `std::sync::mpsc` to `crossbeam-channel`

the project can still make the same essential claim:

- the deterministic execution semantics and runtime refinement are verified
- the implementation relies on a small trusted concurrency substrate

What changes is only the membership of that substrate TCB, not the shape of the
verified argument.

The docs now say explicitly which libraries are trusted:

- standard library (`std::sync::Mutex`, `std::sync::Condvar`, `std::thread`)
- `dashmap` (sharded concurrent hash map)
- `crossbeam-channel` (MPMC channel)

## Benchmarking Questions for the Next Phase

When benchmarking begins, isolate:

1. registration throughput with no waits
1. dependency-heavy wait latency
1. small-task scheduling overhead
1. wide write-set submission cost
1. throughput under high contention on the same objects

Those measurements should tell us whether the first bottleneck is:

- waiting
- VDC registration
- pool queue contention
- or task-spec normalization

## Current Recommendation

The major substrate upgrades (DashMap, crossbeam-channel, Condvar blocking)
are now complete. The remaining performance work should focus on:

- reducing per-task allocation overhead (result channel, initial-version fast path)
- benchmarking to identify whether further optimization is worthwhile
- keeping the protocol and lifecycle reasoning verified
