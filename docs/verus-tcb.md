# What to Verify, What to Trust: TCB Methodology Across Verus Projects

> The practical guide to drawing trust boundaries in Verus-verified systems.
> Nobody verifies everything. The question is *where* you draw the line and *why*.

---

## The Short Answer

**No project implements everything in vstd or pure Verus.** Every single one defines a
trust boundary and explicitly leaves significant code as "trusted" (unverified). The
difference between projects is *where* they draw that line and *what guarantee* they
claim as a result.

There is a spectrum:

```
More trusted (less verified)                    More verified (less trusted)
    ←─────────────────────────────────────────────────────→
    
    Anvil          CortenMM       VeriSMo        Allocator       Verdict/Vest
    (verify logic, (verify locks  (verify most   (verify almost  (end-to-end
     trust K8s     + operations,   of the SM,     everything,     verified,
     runtime)       trust rest     trust crypto   trust OS        published as
                    in safe Rust)  + HW model)    syscalls)       crate)
```

---

## The Universal TCB in Every Verus Project

Every Verus project shares this irreducible trusted base:

1. **The top-level specification** — what you *claim* the system does. If the spec is wrong, verification is meaningless. This is always trusted and always needs human review.

2. **The Verus verifier itself** — could have bugs.

3. **Z3 (the SMT solver)** — could have bugs.

4. **The Rust compiler (rustc)** — compiles verified code to machine code. Could miscompile.

5. **The hardware** — the CPU actually executes what rustc emits.

The Verus SOSP'24 paper states this explicitly: "Any verification result is limited by its TCB. Verus's results depend on the correctness of the top-level specifications, the Verus verifier, the solvers it relies on, and the Rust compiler."

You cannot escape these. Don't worry about them — accept them as baseline.

---

## How Each Project Draws Its Line

### 1. Verified Memory Allocator — "Verify Everything Below the OS"

**Claim**: Full functional correctness of malloc/free, including thread-safety and concurrency.

**What's verified**:
- All allocation/deallocation logic
- Thread-local data structures
- Cross-thread atomic operations (thread_free lists)
- Memory layout invariants (segments, pages, blocks)
- 743+ functions verified

**What's trusted (`external_body` or `external`)**:
- OS system calls: `mmap`, `mprotect`, `munmap` (memory from the OS is assumed to work)
- Thread creation/management (the OS spawns threads correctly)
- Atomic instruction semantics (CAS does what the hardware says it does)
- The `libc` dependency layer

**The philosophy**: "We're verifying the allocator, not the OS. The OS provides raw memory pages; we verify that we manage them correctly."

**Proof-to-code ratio**: ~4.9:1

### 2. Anvil (Kubernetes Controllers) — "Verify the Controller Logic, Trust the Platform"

**Claim**: The controller correctly implements Eventually Stable Reconciliation (liveness + safety).

**What's verified**:
- The controller's reconcile state machine
- That the implementation conforms to the abstract model
- That the model satisfies ESR under the environment assumptions
- Temporal logic proofs of liveness

**What's trusted (significant!)**:
- **The entire Kubernetes runtime** (API server, etcd, scheduler)
- **The kube-rs client library** (trusted shim layer between verified controller and K8s)
- **The environment model** (the paper's model of how K8s behaves — this is a spec assumption)
- **The TLA embedding** (temporal logic operators defined on top of Verus)
- **The `deps_hack/` directory** — literally called a "temporary hack to import unverified external Rust modules"
- Network behavior, crash/restart semantics

**The philosophy**: "We verify that the controller logic is correct *assuming* the platform behaves as modeled. The value is in catching the subtle logic bugs (like the intermediate-state bugs that plague real controllers), not in verifying Kubernetes itself."

**Proof-to-code ratio**: 4.5–7.4:1

### 3. VeriSMo (Confidential VM Security Module) — "Verify Security-Critical Code, Trust Hardware + Crypto"

**Claim**: Functional correctness, secure information flow, and VM confidentiality/integrity.

**What's verified**:
- All VERISMO code paths (initialization, guest APIs, memory management)
- Permission-based reasoning for all hardware resource access
- Information flow (secrets don't leak to shared memory)
- VM integrity against malicious hypervisor
- Two-layer proof (machine model + implementation)

**What's trusted**:
- **The HACL* cryptographic library** — explicitly trusted to avoid duplicating verification. The paper says: "We integrated a verified cryptographic library which we trust completely."
- **The hardware model** — the abstract machine model of AMD SEV-SNP. If AMD's hardware doesn't match the model, the proof is void.
- **32 `unsafe` blocks** (compared to 235 in COCONUT-SVSM and 150 in AMD SVSM)
- **Core Rust library** (no_std core)
- **Boot/startup assembly code**

**The philosophy**: "We verify everything we wrote, trust the hardware spec and the crypto library. The two-layer split lets us isolate hardware trust from implementation correctness."

**Proof-to-code ratio**: Not publicly reported as a ratio, but verifies in ~6 minutes on 32 cores.

### 4. CortenMM (OS Memory Management) — "Verify the Core, Enforce Safe Rust Everywhere Else"

**Claim**: Synchronization correctness of the transactional MMU interface + functional correctness of basic operations.

**What's verified** (in Verus):
- Both locking protocols (CortenMMrw and CortenMMadv)
- Functional correctness of RCursor operations (query, map, unmap, mark)
- Page table well-formedness invariants
- Mutual exclusion properties

**What's trusted but constrained** (safe Rust, not Verus-verified):
- Everything *outside* the transactional interface: usage statistics, physical page allocation, system call handlers, etc.
- This code is forced to use `#![deny(unsafe_code)]`, meaning it *cannot bypass the verified interface*
- Safe Rust gives: memory safety, data-race freedom, no direct MMU access

**What's fully trusted**:
- The Rust compiler's enforcement of `unsafe` denial
- Hardware behavior of the MMU
- Interrupt handling code

**The philosophy**: "Verify the core concurrency code (where bugs are catastrophic and hard to find). Use safe Rust for everything else — it can't violate the verified invariants. The safe Rust boundary is a *static enforcement mechanism* that amplifies the value of the verification."

This is arguably the most pragmatic approach. The paper explicitly says: "Our industry partners view testing alone as insufficient for the complicated yet critical MM, especially for a new implementation."

### 5. Verdict/Vest (Crypto Libraries) — "End-to-End Verified, Published as a Crate"

**Claim**: End-to-end verified X.509 certificate validation / binary parsing round-trip correctness.

**What's verified**:
- Certificate parsing
- Path building and validation
- Policy conformance (Chrome, Firefox, OpenSSL models)
- Round-trip properties (parse ∘ serialize = identity)

**What's trusted**:
- Cryptographic primitives (from AWS-LC and libcrux — with an option for `--features verified-crypto` that uses only verified primitives)
- The Rust runtime

**The philosophy**: "Ship a verified crate that users can `cargo add` and use like any other library. The trust boundary is at the crypto primitives — we offer a flag to make even those verified."

This is the gold standard for usability: the verification is invisible to the user.

### 6. PoWER / CapybaraKV (Storage) — "Verify Crash Consistency, Trust the Rust Compiler for Layout"

**Claim**: Crash consistency, corruption detection, functional correctness.

**What's verified**:
- All storage operations (append, read, recover)
- Crash consistency (PoWER preconditions on every write)
- CRC-based corruption detection
- Concurrency (CapybaraKV's concurrent operations)

**What's trusted with a twist**:
- **`pmcopy` crate**: A trusted Rust crate that generates Verus ghost code for type layout information. It uses the *Rust compiler* (not Verus) to check type layout safety via compile-time assertions. The paper says: "We tackle this issue by using the powerful Rust compiler to check properties that Verus cannot."
- PM hardware behavior (persistence semantics)

**The philosophy**: "Use the Rust compiler and Verus as complementary verification tools. Each checks what it's good at. The trust boundary is minimized by leveraging both."

### 7. vOSTD / Asterinas — "Incremental Verification of a Production OS"

**Claim**: Soundness of OSTD's memory management subsystem (ongoing work).

**What's verified** (so far):
- Page allocation and management
- Page table operations
- Core memory management invariants

**What's trusted**:
- Everything outside `ostd/src/mm` and `boot/memory_region.rs`
- The rest of the Asterinas kernel (130K+ lines)
- All device drivers

**The philosophy**: "Start with the highest-risk unsafe code (memory management), verify it, then expand. The framekernel architecture means all unsafe code is confined to OSTD, so verifying OSTD gives memory safety guarantees for the *entire* kernel."

---

## The Four Strategies for Drawing Trust Boundaries

Looking across all projects, there are four recurring strategies:

### Strategy 1: "Verify the Protocol, Trust the Platform"
**Used by**: Anvil, IronKV

You verify your *logic* (the controller's reconciliation algorithm, the distributed protocol) but trust the underlying platform (Kubernetes, the network). Your verification guarantee is: "If the platform behaves as modeled, our logic is correct."

**When to use**: Your system runs on top of a complex platform you can't verify. The bugs you care about are logic bugs, not platform bugs.

**What your agent needs**: A `spec` model of the platform's behavior (as `external_body` functions with specifications). Then verify your logic against that model.

### Strategy 2: "Verify the Core, Enforce the Boundary with Safe Rust"
**Used by**: CortenMM, Asterinas/vOSTD

You verify the critical concurrent/unsafe kernel, then use Rust's type system (`#![deny(unsafe_code)]`) to guarantee that the rest of the code can only interact through the verified interface.

**When to use**: You have a clear architectural boundary between "dangerous code" and "business logic." The dangerous code is small enough to verify; the business logic is too large but can be constrained.

**What your agent needs**: A verified API layer with strong pre/postconditions. The rest of the code uses this API through safe Rust.

### Strategy 3: "Verify Everything We Wrote, Trust External Libraries"
**Used by**: VeriSMo, Verified Memory Allocator, CapybaraKV

You verify all your own code but explicitly trust well-established external components (crypto libraries, OS syscalls, hardware specs).

**When to use**: Your system is self-contained enough that you can verify all of it, but depends on external components that are either already verified elsewhere or would require re-implementing the world.

**What your agent needs**: `external_body` wrappers for external library calls with specs that match the library's documentation.

### Strategy 4: "End-to-End Verified Library"
**Used by**: Verdict, Vest

You verify the entire library from specification to implementation, publishing it as a usable crate. Trust is pushed to the very edge (crypto primitives, runtime).

**When to use**: You're building a library (not a system) and correctness is the selling point. The scope is narrow enough to verify completely.

**What your agent needs**: Full Verus implementation of everything. This is the most work but gives the strongest guarantee.

---

## Practical Guide: What Should YOUR Agent Do?

### Step 1: Define What You're Claiming

Write down, in English, what property you want to guarantee. Examples:
- "The lock protocol never allows two threads to hold the lock simultaneously"
- "The message parser never produces output that doesn't round-trip"
- "The controller eventually reconciles to the desired state"

This becomes your top-level `spec`. It's **always trusted** — there's no escaping the need for human judgment about whether the spec is right.

### Step 2: Identify the Minimal Kernel to Verify

Ask: "What code, if it were buggy, would violate my claimed property?" That's what you verify.

For CortenMM, it was the locking protocol + page table operations.
For Anvil, it was the reconcile state machine.
For VeriSMo, it was the security module's interaction with hardware.

### Step 3: Define Your Trust Boundary with `external_body`

For everything outside the verification kernel, create `external_body` wrappers:

```rust
// You're NOT verifying the network library. You're SPECIFYING its behavior.
#[verifier::external_body]
fn send_request(req: Request) -> (resp: Response)
    ensures resp.matches_request(req),
           resp.is_valid(),
{
    // This body is not checked by Verus.
    // The ensures clause is your ASSUMPTION about the network.
    actual_network_library::send(req)
}
```

**Every `external_body` is an assumption.** Document it. Review it. Keep the list short.

### Step 4: Use Safe Rust as a Force Multiplier

If your architecture has a verified kernel and an unverified outer layer:
```rust
// In the unverified outer module:
#![deny(unsafe_code)]

// This module can ONLY interact with the MMU through the verified API.
// It cannot bypass the locking protocol.
// Rust's type system enforces this.
fn handle_page_fault(addr: usize) {
    let cursor = addr_space.lock(range);  // verified lock protocol
    cursor.map(addr, phys_page);          // verified map operation
    // cursor.drop() releases locks       // verified unlock
}
```

### Step 5: Decide on the Proof-to-Code Budget

From real projects:

| Approach | Proof:Code Ratio | Developer Effort |
|----------|-----------------|------------------|
| Verify protocol only (Anvil) | 4.5–7.4:1 | Moderate |
| Verify core + safe boundary (CortenMM) | ~5:1 for core | Low for outer |
| Verify everything you wrote (Allocator) | 4.9:1 | High |
| Verify end-to-end library (Verdict) | Higher | Very high |
| OS page table | 13.3:1 | Very high |

A rough rule: expect 5–10 lines of proof per line of verified exec code. If that's too expensive for your entire codebase, narrow the verification kernel.

---

## Common `external_body` Patterns You'll See Everywhere

### OS/System Calls
```rust
#[verifier::external_body]
fn mmap(addr: usize, len: usize) -> (ptr: *mut u8)
    ensures ptr != null ==> valid_range(ptr, len)
{ /* trusted */ }
```

### Crypto Primitives
```rust
#[verifier::external_body]
fn sha256(data: &[u8]) -> (hash: [u8; 32])
    ensures hash == spec_sha256(data@)
{ /* trusted: delegates to HACL* or AWS-LC */ }
```

### Network/API Calls
```rust
#[verifier::external_body]
fn kube_get(key: ObjectRef) -> (resp: KubeResponse)
    ensures resp.key == key,
            resp.is_get_response(),
{ /* trusted: delegates to kube-rs */ }
```

### Concurrency Primitives
```rust
#[verifier::external_body]
fn spawn_thread<F: FnOnce() + Send>(f: F)
    // No postcondition — the proof happens through ghost token passing
{ /* trusted: delegates to std::thread::spawn */ }
```

### Hardware Specs
```rust
// Trusted model of what the hardware does
#[verifier::external_body]
fn pvalidate(addr: usize, perm: Tracked<PagePerm>) -> (result: u64)
    ensures result == 0 ==> perm@.validated(),
{ /* trusted: CPU instruction */ }
```

---

## The Bottom Line

**You don't need to implement everything in Verus.** You need to:

1. **Clearly define what property you're guaranteeing** (the spec — always trusted)
2. **Identify the minimal code that could violate that property** (verify this)
3. **Wrap everything else in `external_body` with specs** (these are your assumptions)
4. **Use safe Rust to prevent the unverified code from bypassing verified code** (free enforcement)
5. **Document your TCB** (every paper has a "TCB" or "Assumptions" section)

The verification community considers this completely legitimate. Every OSDI/SOSP paper in this space does it. The key is being *explicit* about what you trust and why.
