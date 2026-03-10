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
- spin waiting instead of parking
- a globally locked slot table instead of a concurrent map
- some proof-alignment data still carried as real exec data

By contrast, most of the visible proof machinery in:

- `verified_rt/lifecycle.rs`
- `verified_rt/signal_facts.rs`
- `verified_rt/vdc/vdc_linking.rs`
- much of `verified_rt/vdc/vdc_model.rs`

is erased and should not be treated as runtime cost.

## Static Findings

### 1. Busy-wait dependency waiting is the biggest likely CPU cost

Current `verified_rt` behavior:

- `VerifiedNotify::wait()` spin-loops on an atomic flag
- pool workers remain occupied while waiting

Current `unverified_rt` behavior:

- waits use `tokio::sync::Notify::notified().await`
- the waiting task does not burn CPU while stalled

Implication:

- under real dependency stalls, `verified_rt` will likely waste CPU and reduce
  throughput significantly

First optimization target:

- replace the spin-wait signal with a blocking one-shot signal

Reasonable options:

- `std::sync::Condvar`
- `std::thread::park` / `unpark`

### 2. VDC registration currently takes the global write lock too often

Current `verified_rt` behavior:

- `VerifiedVdc` uses `RwLock<HashMap<...>>`
- `get_or_create(...)` acquires a write lock
- registration calls `get_or_create(...)` once per prior slot and once per next
  slot

Current `unverified_rt` behavior:

- `VersionedDependencyController` uses `DashMap`
- registration uses per-entry access rather than a single global map lock

Implication:

- the verified implementation likely pays unnecessary lock contention during
  registration, especially under high task concurrency or wide write sets

First optimization target:

- batch a whole registration under one write lock, even if the implementation
  stays `RwLock<HashMap<...>>`

Second optimization target:

- if needed after measurement, move the exec shell to a sharded map or
  concurrent map

### 3. Some proof-alignment data still exists as concrete runtime data

Current `verified_rt` behavior:

- `VerifiedRtExecHandleBundle` carries `prior_slots` and `next_slots`
- the worker uses only `prior_handles` and `next_handles`

Implication:

- two extra vectors are allocated, populated, moved, and dropped per task even
  though the worker does not need them to run

Optimization target:

- keep slot/handle alignment as tracked or ghost-side witness data
- reduce the runtime exec bundle to only the handles needed by the worker

This is the clearest current example of proof structure leaking into runtime
cost.

### 4. `TaskSpec` validation is quadratic today

Current `verified_rt` behavior:

- `TaskSpec::try_new(...)` checks uniqueness with a nested scan

Current `unverified_rt` behavior:

- duplicate objects are filtered with a `HashSet`

Implication:

- large write sets will pay `O(n^2)` construction cost at the verified-runtime
  boundary

Optimization target:

- validate uniqueness with an exec `HashSet`
- prove that successful validation implies `TaskSpec::well_formed()`

This should preserve the current clean public contract while reducing runtime
cost.

### 5. The current thread pool is correct but intentionally simple

Current `verified_rt` behavior:

- fixed-size worker pool
- single `mpsc::Receiver` behind a `Mutex`
- one boxed closure per task
- one result channel per task
- `catch_unwind` around every submitted task

Implication:

- the pool almost certainly loses to Tokio for small tasks or queue-heavy
  workloads

Optimization targets:

- improve the queue implementation
- optionally provide a cheaper detached task path if some callers do not need
  `PoolHandle<T>`
- consider making panic capture configurable if that cost matters in practice

## Priority Order

Recommended implementation order:

1. Replace spin waiting with a blocking one-shot signal.
1. Batch VDC registration under one lock.
1. Remove concrete `prior_slots` / `next_slots` from the exec bundle.
1. Make `TaskSpec` validation `O(n)`.
1. Revisit the pool queue only after the first four changes are measured.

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

- blocking one-shot signal instead of spin-wait
- better queue inside the pool
- better concurrent map inside the VDC exec shell

### Claim Language If We Upgrade the Substrate

If `verified_rt/` switches from:

- `RwLock<HashMap<...>>` to `DashMap` or sharded locks
- `std::sync::mpsc` to a faster queue
- spin-wait notify to `Condvar` or parking

the project can still make the same essential claim:

- the deterministic execution semantics and runtime refinement are verified
- the implementation relies on a small trusted concurrency substrate

What changes is only the membership of that substrate TCB, not the shape of the
verified argument.

The docs should then say explicitly which libraries are trusted:

- standard library only, or
- standard library plus named concurrency crates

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

The best current argument is:

- yes, it is reasonable to trust a faster threadpool or concurrent hashmap in
  `verified_rt/`
- no, it is not reasonable to move `verified_rt/` back onto Tokio-style opaque
  async waiting

So the next performance work should focus on:

- improving the existing synchronous trusted substrate
- keeping the protocol and lifecycle reasoning verified
- documenting any added library trust explicitly
