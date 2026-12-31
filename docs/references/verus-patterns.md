# Deep Dive: How Verus Projects Handle System-Level Verification

> A synthesis of patterns, tricks, and common wisdom extracted from the papers and codebases
> of all major Verus-verified systems — focused on atomics, threads, concurrency, async,
> transactions, and crash consistency.

______________________________________________________________________

## Table of Contents

1. [The Core Abstraction: VerusSync](#1-the-core-abstraction-verussync)
1. [Atomics and Low-Level Concurrency](#2-atomics-and-low-level-concurrency)
1. [Locks, Reader-Writer Patterns, and Mutual Exclusion](#3-locks-reader-writer-patterns-and-mutual-exclusion)
1. [Thread-Local vs. Shared State Decomposition](#4-thread-local-vs-shared-state-decomposition)
1. [Modeling Async and Distributed Systems](#5-modeling-async-and-distributed-systems)
1. [Transactional Interfaces for Concurrent Systems](#6-transactional-interfaces-for-concurrent-systems)
1. [Crash Consistency and Persistent Storage](#7-crash-consistency-and-persistent-storage)
1. [Permission-Based Reasoning for Hardware Resources](#8-permission-based-reasoning-for-hardware-resources)
1. [EPR Mode and Selective Full Automation](#9-epr-mode-and-selective-full-automation)
1. [System Idioms: Bit-Vectors, Nonlinear Arithmetic, Proof by Computation](#10-system-idioms-bit-vectors-nonlinear-arithmetic-proof-by-computation)
1. [Structuring Proofs for Large Systems](#11-structuring-proofs-for-large-systems)
1. [Summary of Key Patterns](#12-summary-of-key-patterns)

______________________________________________________________________

## 1. The Core Abstraction: VerusSync

**Source**: Verus SOSP'24 paper (Lattuada et al.), Hance PhD thesis Ch.3-5

VerusSync is the single most important concept for system-level verification in Verus. It is a DSL for specifying concurrent protocols as *state transitions*, which Verus then automatically converts into *ghost resources* (tokens) that threads manipulate through Rust's ownership system.

### The Two Big Ideas

**Idea I — Resource Algebras**: Concurrent separation logic (CSL) uses "ghost resources" to maintain invariants across threads. A resource algebra defines a set of rules for creating, splitting, and combining these ghost resources. In Verus, this is checked by Rust's borrow checker rather than a dedicated separation logic checker — this is what makes Verus dramatically more automated than Iris/Coq-based approaches.

**Idea II — Transitions as the Central Object**: Traditional resource algebras require developers to think in terms of monoid composition — technically correct but unintuitive. VerusSync flips this: you specify *transitions* (like in TLA+ or Ivy) with enabling conditions and state updates. VerusSync then *derives* the resource algebra automatically. The developer's job is to supply an inductive invariant, just like a loop invariant.

### How It Works in Practice

```
// 1. Define FIELDS with sharding strategies
fields {
    #[sharding(variable)]  pub counter: int,      // one shard, single owner
    #[sharding(constant)]  pub max: int,           // all threads can read
    #[sharding(map)]       pub per_thread: Map<ThreadId, State>,  // one shard per key
}

// 2. Define TRANSITIONS
transition!{ increment() {
    require pre.counter < pre.max;
    update counter = pre.counter + 1;
}}

// 3. Supply an INDUCTIVE INVARIANT
#[invariant]
pub spec fn inv(&self) -> bool {
    self.counter <= self.max
}
```

Verus then auto-generates token types (ghost resources) that the developer manipulates in their executable code. Each transition becomes a ghost operation that consumes and produces tokens.

### Sharding Strategies (Critical Concept)

The sharding strategy determines how a field's value maps to individual ghost tokens owned by different threads:

| Strategy | Meaning | Use Case |
|----------|---------|----------|
| `variable` | One token owns the entire value | Tail pointer, single-writer state |
| `constant` | All tokens can read; no one modifies | Buffer size, configuration |
| `map` | One token per key-value entry | Per-thread state, per-node state |
| `option` | Either nobody or exactly one thread owns it | Optional ownership transfer |
| `multiset` | Tokens are multiset elements | Message queues, channels |
| `count` | Tokens represent fractional "shares" | Reader-writer counting |
| `persistent_map` | Immutable once set, permanently readable | Once-established facts |
| `not_tokenized` | Used only in invariant, not sharded | Internal bookkeeping in proofs |

These strategies together define the monoid in the underlying resource algebra — but you never have to think about monoids.

______________________________________________________________________

## 2. Atomics and Low-Level Concurrency

**Source**: Hance thesis §3.4.4, Verified Memory Allocator, NR Library

### The Atomic Invariant Pattern

In Verus, an `AtomicU64` (or similar) is always paired with a ghost invariant that says what the atomic value "means" in terms of ghost state. When a thread atomically reads or CAS's the value, it temporarily opens the invariant, accesses the ghost state, and closes it again — all within a single atomic step.

```rust
// Conceptual pattern (from Hance thesis):
struct MyAtomic {
    value: AtomicU64<_, MyInvariant, _>,
    // The invariant connects the physical u64 value to ghost tokens
}

// When you do an atomic load or CAS:
// 1. Open the invariant (get ghost state)
// 2. Read/update the physical value
// 3. Update ghost state to match
// 4. Close the invariant (prove it still holds)
```

The key constraint: **the invariant must be restored within a single atomic step**. You can't hold an atomic invariant open across multiple instructions. This is what distinguishes atomic invariants from local invariants.

### Ghost Invariants vs. Local Invariants

From the Hance thesis, there are two types:

- **`AtomicInvariant`**: Can be opened by *any* thread, but only during a *single atomic step*. Used for shared state protected by atomics.
- **`LocalInvariant`**: Can only be opened by the thread that created it, but can be held open across multiple instructions. Used for thread-local reasoning.

### Practical Example: Compare-And-Swap in the NR Library

In the Node Replication ring buffer, the tail pointer is an atomic value. Its ghost shard (`#[sharding(variable)]`) is associated with the physical atomic word. To perform a CAS:

1. Thread owns the ghost "tail shard" token
1. Thread atomically reads old tail value, computes new value
1. CAS on the atomic: if successful, update the ghost token to reflect the new value
1. If CAS fails: retry (the ghost token hasn't changed)

The key trick: **the `deposit` / `withdraw` / `guard` pattern**. You `deposit` a ghost token into an atomic invariant (transferring ownership to the invariant), then later `withdraw` it back. A `guard` lets you read ghost state from the invariant without taking ownership — analogous to a shared/read borrow.

______________________________________________________________________

## 3. Locks, Reader-Writer Patterns, and Mutual Exclusion

**Source**: Hance thesis §3.6.4, CortenMM (SOSP'25), vOSTD

### Verified Mutex Pattern

A mutex in Verus wraps: (1) a physical lock (e.g., `AtomicBool`), and (2) a ghost invariant that, when the lock is acquired, releases ownership of some ghost token to the acquirer. When the lock is released, the token is deposited back.

```
// Simplified pattern from Hance thesis:
VerusSync definition for a lock:
fields {
    #[sharding(variable)] pub locked: bool,
    #[sharding(storage_option)] pub stored_value: Option<V>,
}

transition!{ acquire() {
    require pre.locked == false;
    update locked = true;
    withdraw stored_value -= Some(let v);  // caller gets ownership of v
}}

transition!{ release(v: V) {
    require pre.locked == true;
    update locked = false;
    deposit stored_value += Some(v);  // caller gives up ownership of v
}}
```

The `storage_option` sharding strategy means the stored value is "inside" the lock — the lock invariant owns it when locked, and the acquiring thread owns it when unlocked.

### CortenMM's Hierarchical Locking Protocol

CortenMM (SOSP'25 Best Paper) introduces a particularly elegant pattern for verifying hierarchical locking on page tables. Key insights:

**Compartmental Proof**: CortenMM separates the verification into two loosely coupled modules:

- **AddrSpace module** (L10): performs the locking protocol
- **RCursor module** (L12): manipulates the page table

This separation means the locking correctness proof doesn't need to reason about page table operations, and vice versa.

**Two locking protocols verified**:

1. **CortenMMrw** (readers-writer locks): Simple top-down traversal. Read-lock each level during descent, then write-lock the "covering" page table page. Verified property: mutual exclusion — overlapping ranges are serialized.
1. **CortenMMadv** (lock-free traversal + RCU): Uses RCU for read-side traversal, exclusive locks for modification. Verified properties: mutual exclusion + stale-detection (a "stale" flag indicates a page table node is being removed).

**Key verification trick for CortenMMadv**: The `stale` flag serves as a *linearization signal*. If a thread locks a page table page and finds it stale, it knows a concurrent unmap is in progress and retries. The proof shows this retry loop always makes progress because stale pages are never un-staled.

### The "Atomic Tree Spec"

CortenMM defines a novel specification called the "Atomic Tree Spec" — an abstract state machine where:

- State = Map from page-table-node-ID → {Unlocked, ReadLocked(count), WriteLocked}
- Transitions correspond to lock/unlock operations
- Invariant: a write-locked node implies no other thread has any lock on it or its descendants within the specified range

This approach lets them reason about hierarchical locking without reasoning about the actual page table content.

______________________________________________________________________

## 4. Thread-Local vs. Shared State Decomposition

**Source**: Verified Memory Allocator (Hance thesis Ch.9.3), CortenMM

### The Mimalloc Allocator Pattern

This is one of the most instructive examples of how to handle thread-level concurrency in Verus. The mimalloc allocator has three categories of data:

1. **Thread-local data**: Each thread has a `ThreadLocalState` struct containing its heap, pages, segments. This is *never* accessed by other threads during normal operation.
1. **Shared data**: Certain fields (e.g., `thread_free` free-list within each page) can be accessed by other threads (to return memory to a remote thread's page).
1. **Atomics**: The `thread_free` list head is an atomic pointer that other threads CAS into.

The verification trick: **split each data structure into "local" and "shared" parts**.

```
// From Hance thesis §9.3.3:
struct PageHeader {
    // Local fields — only the owning thread accesses these
    local_free_list: *mut Block,
    used_count: u32,

    // Shared field — other threads CAS into this atomically
    thread_free: AtomicPtr<Block>,
}
```

The ghost proof maintains:

- A `PointsTo` permission for each local field, owned by the thread
- An `AtomicInvariant` for the shared `thread_free` field, which any thread can open during a CAS

**Key insight from the thesis**: "The structure of the concurrent code is thus: most of the time, a thread does its own local operations; occasionally it does atomic operations on shared data." The proof mirrors this structure exactly — most proof obligations are simple sequential reasoning on local state, with occasional atomic invariant openings.

### No Thread Pools, No Channels — By Design

The allocator verification deliberately avoids Rust's standard concurrency primitives. Instead:

- Thread creation is modeled as spawning a closure that receives ghost tokens as arguments
- There are no channels; cross-thread communication happens exclusively through atomics
- There are no thread pools; each thread manages its own `ThreadLocalState`

When a thread terminates, its memory segments are placed on a global `abandoned` list (an atomic linked list), which other threads can later reclaim.

______________________________________________________________________

## 5. Modeling Async and Distributed Systems

**Source**: Anvil (OSDI'24), IronKV

### Anvil's State Machine Pattern for Async

Anvil verifies Kubernetes controllers — inherently async programs that reconcile cluster state via REST API calls. Verus has **no native async/await support**. Anvil's workaround is both elegant and general:

**Model reconciliation as an explicit state machine**:

```rust
enum ReconcileState {
    CheckService,
    ReconcileService,
    CheckConfigMap,
    ReconcileConfigMap,
    CheckStatefulSet,
    ReconcileStatefulSet,
    Done,
    Error,
}

fn step(d: &Desired, response: Resp, state: State) -> (State, Request) {
    match state {
        CheckService => {
            let req = KubeGet { /* service */ };
            (ReconcileService, req)
        }
        ReconcileService => {
            if response.is_ok() {
                let update_req = /* ... */;
                (CheckConfigMap, update_req)
            } else { /* ... */ }
        }
        // ...
    }
}
```

**Each state transition produces at most one external request.** This makes each transition atomic with respect to cluster-state changes — critical for verification.

### TLA Embedding in Verus

Since Verus doesn't support temporal logic natively, Anvil builds a TLA library on top of first-order logic:

- `spec fn eventually(p: StatePredicate) -> bool`
- `spec fn always(p: StatePredicate) -> bool`
- `spec fn leads_to(p: StatePredicate, q: StatePredicate) -> bool`

Temporal operators are defined over infinite traces (sequences of states). The key proof rule is **WF1 (Weak Fairness 1)**: "If action A is always enabled and fairly scheduled, and A can make P lead to Q, then P leads-to Q."

Anvil pre-packages common temporal reasoning patterns as reusable lemmas, so controller developers don't need to reason about raw temporal logic.

### The ESR Specification

Anvil's core spec is **Eventually Stable Reconciliation**:

```
∀d. □(□desire(d) → ◇□match(d))
```

"For every desired state d: if at some point the desired state stops changing, then eventually the cluster state will match d and remain matched forever."

This is verified by splitting into two lemmas:

1. **Progress**: From any state, the controller eventually reaches the desired state (assuming a stable environment)
1. **Stability**: Once matched, the controller maintains the desired state

### IronKV's Distributed Protocol Verification

IronKV (ported from IronFleet) models network messages as an abstract multiset. Each send adds a message to the multiset; each receive removes one. State machine refinement proves that the implementation's transitions correspond to the protocol's abstract transitions.

The EPR mode trick (see §9 below) is used heavily here: the delegation map's complex invariants are automatically verified by switching to EPR mode for that specific module.

______________________________________________________________________

## 6. Transactional Interfaces for Concurrent Systems

**Source**: CortenMM (SOSP'25)

CortenMM's transactional interface is a novel verified pattern for systems that need atomicity over a set of operations:

### Design

```rust
impl AddrSpace {
    pub fn lock(&self, range: Range<Vaddr>) -> RCursor;
    // Returns a cursor that exclusively owns the range
}

impl RCursor {
    pub fn query(&mut self, addr: Vaddr) -> Status;
    pub fn map(&mut self, addr: Vaddr, page: PhysPage);
    pub fn unmap(&mut self, range: Range<Vaddr>);
    pub fn mark(&mut self, range: Range<Vaddr>, status: Status);
}

impl Drop for RCursor {
    fn drop(&mut self) { /* releases locks */ }
}
```

### Verification Strategy

The transactional interface **decouples concurrency control from operations**:

- Concurrency proof: show that `lock()` correctly serializes overlapping transactions
- Functional correctness proof: show that `query`/`map`/`unmap`/`mark` correctly manipulate the page table *assuming exclusive access*

This decomposition is the key insight — it means the functional correctness proofs are essentially sequential, while the concurrency proofs are purely about the locking protocol.

### Why This Matters for Your Agent

If your system has a set of operations that should execute atomically over some shared resource, the CortenMM pattern is a blueprint:

1. Define a lock acquisition interface that returns a "cursor" or "guard"
1. All operations go through the cursor (enforced by Rust's type system)
1. The cursor's `Drop` releases locks
1. Verify lock correctness separately from operation correctness
1. Use `#![deny(unsafe_code)]` on the rest of the codebase to force all access through the verified interface

______________________________________________________________________

## 7. Crash Consistency and Persistent Storage

**Source**: PoWER / verified-storage (OSDI'25), Verus SOSP'24 §4.2.5

### The PoWER Technique

PoWER (Preconditions on Writes Enforcing Recoverability) is a novel approach that encodes crash-consistency requirements **in the preconditions of storage API methods**, rather than requiring special crash logics.

**Core idea**: Before every write to persistent storage, the developer must prove that if a crash occurs immediately after, the storage can be recovered. This is expressed as a standard Hoare-logic precondition — no temporal logic, no crash Hoare logic, no special language features.

### The Prophecy-Based Storage Model

The storage model has two ghost state components:

```
struct StorageState {
    read_state: Seq<u8>,     // current in-memory view
    durable_state: Seq<u8>,  // what survives a crash
}
```

A write updates `read_state` immediately but `durable_state` is updated non-deterministically (some chunk-granularity sub-writes may or may not become durable). A `flush` makes `durable_state = read_state`. On crash, `read_state` is reset to `durable_state`.

The "prophecy" model simplifies this: instead of tracking outstanding writes as a set, the durable state is pre-determined by a prophecy variable. This reduces crash reasoning to simple two-state comparisons.

### Atomic Checksum Pattern

CapybaraKV introduces a novel `AtomicCrcUpdate` primitive that atomically writes a data structure and its CRC checksum. This is specified as:

- Precondition: the data + CRC, taken together, are a valid entry
- Postcondition: either the write fully completed (data + CRC match) or neither was written
- On recovery: if CRC matches data, the entry is valid; otherwise, roll back

### Combining Crash Consistency with Concurrency

The PoWER paper notes that crash invariants can be built on top of Verus's atomic invariants. The key extension for concurrency: each concurrent writer must prove that its writes, combined with any crash, still satisfy the recoverability predicate. This composes with VerusSync's token-based approach — the "right to write" is a ghost token, and the crash-safety precondition is attached to the token's transition.

______________________________________________________________________

## 8. Permission-Based Reasoning for Hardware Resources

**Source**: VeriSMo (OSDI'24), Page Table verification

### VeriSMo's Two-Layer Verification

VeriSMo faces a unique challenge: the hypervisor can interrupt execution and modify hardware state at any time. This is *external* concurrency that can't be modeled with standard threading.

**Solution: Split verification into two layers**:

**Machine-Model Layer** (upper): An abstract machine model represents physical hardware resources (memory pages, registers, RMP table). Hypervisor actions are transitions in this model. The proof shows that all possible sequences of hardware transitions preserve VM confidentiality and integrity.

**Implementation Layer** (lower): VeriSMo's own code is verified using Rust's ownership + Verus's tracked permissions. Each hardware resource (memory page, register, etc.) has a `tracked` permission token. You can only read/write the resource if you own the token.

The two layers connect via pre/postconditions on hardware operations:

- To write to a page table: must satisfy a precondition (proven in the implementation layer)
- After executing `pvalidate`: can assume a postcondition about the memory page (proven in the machine-model layer)

### Tracked Permissions for Hardware

```rust
// Conceptual pattern from VeriSMo:
tracked struct MemPermission {
    page_id: PageId,
    state: PageState,  // Private, Shared, Invalid
}

// To read a memory page, you need:
fn read_page(addr: usize, perm: &MemPermission) -> u8
    requires perm.page_id == addr / PAGE_SIZE,
             perm.state == Private,
{
    // ... unsafe read, but verified safe by the permission
}
```

This converts unsafe memory operations into safe operations *given the right permission token*. The permission tokens are `tracked` (linear), so they follow Rust's ownership rules — they can't be duplicated, ensuring no two threads simultaneously claim exclusive access.

### Security Type System for Information Flow

VeriSMo introduces a "security type" that tracks both the value and the security label of each variable. For each primitive type, there's a ghost annotation indicating whether the data is secret or public, and at which privilege level. This enforces that secrets never flow to untrusted memory (shared with the hypervisor).

______________________________________________________________________

## 9. EPR Mode and Selective Full Automation

**Source**: Verus SOSP'24 §3.2

### When to Use EPR

EPR (Effectively Propositional) logic is a restricted first-order logic that is *decidable* — meaning Z3 can always determine if a formula is valid, with no manual proof needed. Verus lets you mark specific modules as `#[epr_mode]` for fully automated proofs.

**EPR restrictions**:

- Only Boolean operators, quantifiers, and uninterpreted functions
- No arithmetic (no `+`, `-`, `×`)
- No sequences, no natural numbers directly
- Functions and quantifier alternations must be acyclic

**The killer pattern**: Abstract your complex data structure into EPR, prove complex invariants automatically, then export the results back to the main proof.

### IronKV Delegation Map Example

The delegation map maps key ranges to hosts. Its list-of-pivots implementation leads to many tricky corner cases. The proof was:

1. **Full implementation** in unrestricted Verus (with natural numbers as keys)
1. **EPR abstraction** where keys are an abstract totally ordered set
1. **Invariant** in EPR: fully automatically verified
1. **Export** EPR results back to the implementation proof

The `set` operation required ~300 lines of manual proof in default mode. In EPR mode, the developer writes only the invariant — the rest is automatic.

**Key insight**: "Developing in a restricted logic is no longer an all-or-nothing choice; the developer can blend proof styles as needed."

______________________________________________________________________

## 10. System Idioms: Bit-Vectors, Nonlinear Arithmetic, Proof by Computation

**Source**: Verus SOSP'24 §3.3

### Bit-Vector Reasoning

Systems code is full of bit manipulation. Verus provides `by(bit_vector)` annotations:

```rust
assert(x & 511 == x % 512) by(bit_vector);
```

Inside the assertion, integers are interpreted as SMT bit-vectors (not mathematical integers). Outside, they remain integers for interoperation with specs. This **isolates** bit-vector reasoning from integer reasoning, avoiding the solver instability that plagues other tools.

### Nonlinear Arithmetic

Two modes:

**`by(integer_ring)`**: For equalities involving `+`, `-`, `×`, `%`, constant exponentiation. Decidable and fast:

```rust
proof fn subtract_mod_eq_zero(a: int, b: int, c: int)
    by(integer_ring)
    requires a % c == 0, b % c == 0,
    ensures (b - a) % c == 0
{}
```

**`by(nonlinear_arith)`**: For general nonlinear reasoning. Isolated query with no implicit context — you must explicitly state premises:

```rust
assert(q > 2 ==> (a * a + 1) * q >= (a * a + 1) * 2)
    by(nonlinear_arith);
```

### Proof by Computation

For proof obligations with statically computable answers (e.g., CRC lookup tables, hash function constants):

```rust
assert(crc32_table[42] == 0x1234ABCD) by(compute_only);
```

A built-in symbolic interpreter evaluates the expression at verification time.

______________________________________________________________________

## 11. Structuring Proofs for Large Systems

### Proof-to-Code Ratios (from real systems)

| System | Exec LoC | Proof LoC | Ratio | Verification Time |
|--------|----------|-----------|-------|-------------------|
| IronKV (distributed KV) | 1,314 | 5,541 | 4.2:1 | 39s |
| NR Library (NUMA concurrency) | 792 | 7,157 | 9.0:1 | 176s |
| Page Table | 400 | 5,329 | 13.3:1 | 124s |
| Memory Allocator | 1,606 | 7,882 | 4.9:1 | 88s |
| Storage System (log) | 2,007 | 5,193 | 2.6:1 | 42s |

### Key Structural Lessons

**From the Hance thesis (§9.5.2 "What did we learn?")**:

1. **Separate sequential and concurrent reasoning.** Structure your code so that most functions are purely sequential (operating on locally-owned data). Isolate concurrency to well-defined interfaces (atomics, locks). This makes the bulk of your proof sequential Hoare logic.

1. **Use VerusSync for "protocol" reasoning, not for "data" reasoning.** VerusSync is good at tracking who owns what and when state transitions are valid. Don't try to encode data-structure invariants (like "this is a valid B-tree") in VerusSync — keep those as regular function pre/postconditions.

1. **Inductive invariants are the developer's main creative contribution.** Everything else is relatively mechanical. Invest time in getting the invariant right.

1. **Ghost state should mirror physical state.** Design your ghost tokens to directly correspond to physical data structures. If your system has a per-page metadata array, have a per-page ghost map. This makes the proof obligation at each step obvious: "the ghost state matches the physical state after this operation."

1. **Aggressive context pruning matters.** Verus prunes unreachable definitions from SMT queries. Structure your code into small modules to benefit from this — large monolithic modules produce huge SMT queries that time out.

**From CortenMM**:

6. **Decouple concerns with interfaces.** The transactional interface pattern lets you verify locking separately from functionality. Any system with "acquire → operate → release" can benefit from this.

**From VeriSMo**:

7. **Layer your verification for different sources of concurrency.** If your system has both internal concurrency (threads) and external interference (hardware, network, hypervisor), verify them in separate layers connected by pre/postconditions.

**From Anvil**:

8. **Encode temporal reasoning as state-machine properties.** Don't try to add temporal logic to Verus. Instead, model your system as a state machine and prove state-machine invariants that imply the temporal properties you want.

______________________________________________________________________

## 12. Summary of Key Patterns

### The "Recipe" for Verifying a Concurrent System in Verus

1. **Identify your concurrency pattern**: Is it lock-based mutual exclusion? Lock-free atomics? Message-passing? External interference?

1. **Model it as a VerusSync state machine**: Define fields with appropriate sharding strategies. Define transitions. Supply an inductive invariant.

1. **Split state into thread-local and shared**: Most data should be thread-local (simple sequential verification). Only atomically-accessed data should be shared.

1. **Use the deposit/withdraw/guard pattern for atomics**: Deposit ghost tokens into atomic invariants. Withdraw when you need exclusive access. Guard for read-only access.

1. **Decouple concurrency from functionality**: Verify your locking protocol once. Verify your operations assuming exclusive access. Connect them via interfaces.

1. **Use EPR mode for complex distributed invariants**: If a module's invariants are expressible without arithmetic, EPR gives you free proof automation.

1. **Isolate bit-vector and nonlinear reasoning**: Use `by(bit_vector)` and `by(nonlinear_arith)` annotations. Never mix these with main SMT queries.

1. **For crash consistency**: Encode recoverability as write preconditions (PoWER pattern). Use the prophecy-based storage model for clean two-state crash reasoning.

1. **For async/distributed systems**: Model as explicit state machines with one-request-per-step atomicity. Build TLA operators as a library if you need liveness.

1. **For hardware interaction**: Use tracked permissions for every hardware resource. Layer machine-model proofs above implementation proofs.

### What Verus Currently Cannot Do (Common Agent Pitfalls)

- **No native async/await verification** → model as state machines
- **No native channel verification** → model as ghost multisets or atomic linked lists
- **No native thread pool verification** → model individual threads with ghost token passing
- **Limited trait object support** → avoid dynamic dispatch in verified code
- **No `dyn Trait` in specs** → use generic type parameters instead
- **Standard library types (Vec, HashMap) in exec code** → use `vstd` equivalents or prove your own
- **Closures in verified code** → limited support; prefer explicit state machines

### Essential Reading Order for Agents

1. **Verus Tutorial and Reference** — https://verus-lang.github.io/verus/guide/ (start here)
1. **vstd source** — `source/vstd/` in the Verus repo (learn the standard ghost types)
1. **Hance thesis Ch.3** — the best introduction to VerusSync with worked examples
1. **Verus SOSP'24 paper §3.4** — VerusSync in the context of real systems
1. **Verified Memory Allocator code** — the most complete example of concurrent systems verification
1. **Anvil source** — the canonical pattern for async/distributed verification
1. **CortenMM paper §5** — the best example of compartmental verification of locking protocols

______________________________________________________________________

*Compiled from: Verus SOSP'24, CortenMM SOSP'25, VeriSMo OSDI'24, Anvil OSDI'24,
PoWER OSDI'25, Hance PhD thesis (CMU 2024), and the corresponding GitHub repositories.*
