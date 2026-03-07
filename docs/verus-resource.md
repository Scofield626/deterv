# Verus-Verified Systems: Exhaustive GitHub Repository Reference

> **Purpose**: A reference for agents and developers writing Verus code, showing how established projects handle system verification in practice — including workarounds for unsupported Rust features (channels, thread pools, async, etc.).

______________________________________________________________________

## 1. Verified Systems Projects (Full Verification)

These repos contain **real system implementations** verified with Verus. They are the best references for learning verification patterns.

### 1.1 Distributed Systems & Cloud Infrastructure

**Anvil — Verified Kubernetes Controllers**

- **Repo**: https://github.com/anvil-verifier/anvil (formerly `vmware-research/verifiable-controllers`)
- **Paper**: OSDI 2024, **Best Paper Award**
- **What it verifies**: Liveness and safety of Kubernetes controllers (ZooKeeper, RabbitMQ, FluentBit).
- **Key patterns**: TLA-style temporal logic reasoning built on top of Verus; state-machine modeling of reconciliation loops; environment model for asynchrony, concurrency, and failures. Controllers are written as explicit state machines (initial state → transitions → ending state) because Verus cannot directly verify async/await reconcile loops.
- **Relevance for agents**: Demonstrates how to model asynchronous message-passing systems (like channels) as abstract state machines rather than using Rust's native async primitives. If your agent struggles with channels, this repo shows the canonical workaround.

**IronKV — Verified Distributed Key-Value Store**

- **Repo**: https://github.com/verus-lang/verified-ironkv
- **Paper**: Port of IronFleet's IronKV to Verus
- **What it verifies**: A distributed KV store using sharding for throughput, with verified distribution protocol.
- **Key patterns**: State machine refinement from protocol spec down to Rust implementation; reasoning about network messages, node failures, and distributed invariants.

### 1.2 OS Kernels & Memory Management

**Atmosphere — Verified OS Kernel**

- **Repo**: https://github.com/mars-research/atmosphere
- **Paper**: SOSP 2025
- **What it verifies**: A practical OS kernel in Rust with Verus. Covers IPC, capability-based security, memory management.
- **Key patterns**: Verifying low-level kernel code with raw pointer manipulation; capability verification; kernel/user boundary reasoning.

**Verified Memory Allocator (mimalloc-based)**

- **Repo**: https://github.com/verus-lang/verified-memory-allocator
- **Paper**: SOSP 2024 artifact
- **What it verifies**: A concurrent memory allocator based on mimalloc — 743+ verified functions. Functional correctness of alloc/free, thread-safety.
- **Key patterns**: Since standard Rust abstractions (Box, Vec, Rc) depend on an allocator, this code operates *below* them — it uses raw pointers and manual memory management verified through Verus's `tracked` permissions and ghost state. Shows how to handle concurrency without thread pools, using Verus's `PointsTo` and permission-based ownership.
- **Relevance for agents**: The best example of verifying concurrent, low-level code. Shows exactly how to model thread-local state, atomic operations, and shared mutable state through tracked permissions rather than Rust's standard synchronization primitives.

**CortenMM — Verified OS Memory Management**

- **Repo**: https://github.com/TELOS-syslab/CortenMM-Artifact
- **Paper**: SOSP 2025, **Best Paper Award**
- **What it verifies**: Full-featured MMU memory management with transaction-based concurrency control. Proves mutual exclusion of locking protocols and functional correctness of page table cursor operations.
- **Key patterns**: Compartmental proofs (separate locking protocol proofs from functional correctness); Verus's `tracked` variables for lock invariants; verified transactional interface for MMU operations.

**Verified Page Table Management**

- **Repo**: https://github.com/utaal/verified-nrkernel
- **What it verifies**: OS page table management code + proofs that it conforms to a hardware memory translation model.
- **Key patterns**: Hardware model specification; layered verification (implementation vs. hardware model).

**vOSTD — Verified OS Standard Library (Asterinas)**

- **Repo**: https://github.com/asterinas/vostd
- **Paper**: Ongoing work (Asterinas project)
- **What it verifies**: The unsafe memory management subsystem (page allocation, page tables) of Asterinas's OSTD. Aims to guarantee soundness of the safe API boundary.
- **Key patterns**: Verifying unsafe Rust code underneath a safe API; custom build tooling (`cargo dv`) layered on top of Verus; `axiom_` prefix convention for axiom fns, `lemma_` for proof fns; associated functions preferred over isolated lemmas.

**Verified Node Replication (NR)**

- **Repo**: https://github.com/verus-lang/verified-node-replication
- **What it verifies**: A NUMA-aware concurrent data structure library that creates linearizable concurrent data structures from sequential ones via node replication.
- **Key patterns**: Linearizability proofs; NUMA-aware concurrency verification; converting sequential specs to concurrent implementations.

### 1.3 Security & Cryptography

**VeriSMo — Verified Security Module for Confidential VMs**

- **Repo**: https://github.com/microsoft/verismo
- **Paper**: OSDI 2024, **Best Paper Award**
- **What it verifies**: A Rust-based security module for AMD SEV-SNP confidential VMs. Machine-model to implementation layer verification, covering confidentiality and integrity against untrusted hypervisors.
- **Key patterns**: Permission-based verification for hardware resource access (memory, registers); two-layer verification (machine-model layer + implementation layer); tracked variables as separation-logic-style permissions checked by Rust's borrow checker. Found a real security bug in existing SVSM implementations during verification.
- **Note**: Research prototype (2022–2024), may not build with latest Verus. Best used as a reference for what's possible in low-level verified kernel code.

**OwlC — Verified Security Protocol Compiler**

- **Repo**: https://github.com/secure-foundations/owl
- **Paper**: USENIX Security 2025, **Distinguished Artifact Award**
- **What it verifies**: Compiles security protocol designs (in the Owl DSL) into Verus-verified Rust libraries. The generated Rust code is automatically verified to be a correct implementation of the protocol, with side-channel resistance via Rust's type system.
- **Key patterns**: Automated generation of Verus proof obligations; cryptographic protocol specification in a high-level DSL; computational model adversaries.

**Verdict — Verified X.509 Certificate Validation**

- **Repo**: https://github.com/secure-foundations/verdict
- **Paper**: USENIX Security 2025
- **What it verifies**: End-to-end verified X.509 certificate parsing, path building, and path validation. Includes formal models of Chrome, Firefox, and OpenSSL validation policies.
- **Key patterns**: Policy DSL with proof-producing compiler to efficient Rust; composing verified parsing (via Vest) with verified validation logic; published as a usable crate on crates.io.
- **Relevance for agents**: Shows how to structure a large Verus project as a publishable Rust crate with clean separation between verified and unverified code.

**Vest — Verified Binary Parsing & Serialization**

- **Repo**: https://github.com/secure-foundations/vest
- **Paper**: USENIX Security 2025
- **What it verifies**: Round-trip correctness of binary parsers and serializers (parse then serialize = original bytes). Zero-copy parsing and in-place serialization with no `unsafe`.
- **Key patterns**: Combinator-based parser/serializer library with verified combinators; DSL for binary format specifications; Rust traits and generics for composable verified components.

### 1.4 Storage Systems

**Verified Storage — Crash-Consistent Persistent Memory**

- **Repo**: https://github.com/microsoft/verified-storage
- **Paper**: OSDI 2025 (PoWER), **Distinguished Artifact Award**
- **What it verifies**: Key-value store and append-only log implementations for persistent memory, with verified crash consistency and corruption detection.
- **Key patterns**: Crash-consistency reasoning (what happens if power fails mid-operation); corruption detection verification; persistent memory semantics.

### 1.5 Graph Theory

**Verified Graphs**

- **Repo**: https://crates.io/crates/verified-graphs
- **What it verifies**: Graph specifications and proofs based on W.T. Tutte's graph theory textbook.
- **Key patterns**: Pure mathematical verification; translating textbook proofs to Verus.

______________________________________________________________________

## 2. LLM-Assisted Proof Generation Tools

These are directly relevant if you're using an agent to write Verus code.

**AutoVerus / VeruSAGE — Automated Proof Synthesis**

- **Repo**: https://github.com/microsoft/verus-proof-synthesis
- **Papers**: OOPSLA 2025 (AutoVerus, **Distinguished Artifact Award**), arXiv (VeruSAGE)
- **What it does**: AutoVerus generates proofs for single Verus files. VeruSAGE is an agentic framework using an observation-reasoning-action loop for complex systems verification.
- **Benchmarks included**: Verus-Bench (150 algorithm tasks) and VeruSAGE-Bench (849 systems tasks from verified-storage, verified-memory-allocator, verified-node-replication, verified-ironkv, and Anvil).
- **Relevance for agents**: The VeruSAGE-Bench is the single best resource for understanding what kinds of Verus proofs an LLM agent can and cannot handle. The benchmarks are extracted from real verified systems.

**AlphaVerus — Self-Improving Verified Code Generation**

- **Repo**: https://github.com/cmu-l3/alphaverus
- **Paper**: ICML 2025
- **What it does**: Bootstraps verified code generation through translation from Dafny and self-improving "treefinement."

**Vericoding Benchmark**

- **Repo**: https://github.com/Beneficial-AI-Foundation/vericoding-benchmark
- **Paper**: arXiv 2025
- **What it does**: Benchmark for formally verified program synthesis tasks.

______________________________________________________________________

## 3. Verus Tooling & Infrastructure

**Verus itself**

- **Repo**: https://github.com/verus-lang/verus
- **Key directories for agents**:
  - `source/rust_verify/example/` — standalone examples
  - `source/vstd/` — the verified standard library (essential reference for ghost types, permissions, sequences, maps, etc.)
  - `source/rust_verify_test/` — unit tests showing syntax and features

**Verus SOSP 2024 Artifact**

- **Repo**: https://github.com/verus-lang/paper-sosp24-artifact
- **What it contains**: Reproducible artifact for the Verus systems paper, tying together the allocator, NR library, IronKV, and page tables.

**Leaf — Modularity for Temporary Sharing**

- **Repo**: https://github.com/secure-foundations/leaf
- **Paper**: OOPSLA 2023
- **What it provides**: A library for reasoning about temporary sharing (borrows) in separation logic within Verus. Essential for verifying code with shared references.

**Cazamariposas / Mariposa — SMT Instability Debugging**

- **Repo**: https://github.com/secure-foundations/mariposa
- **Paper**: CADE 2025
- **What it does**: Debugs SMT proof instability — when your Verus proofs sometimes pass and sometimes fail due to Z3 nondeterminism.
- **Relevance for agents**: If your agent's proofs are flaky (verify sometimes, fail other times), this tool helps diagnose why.

______________________________________________________________________

## 4. Common Wisdom & Practical Patterns

Based on how these projects work around Verus's current limitations:

### Handling Concurrency (No Native Channels/Thread Pools)

- **Don't try to verify Rust channels or thread pools directly.** Verus does not support them.
- **Model concurrency as state machines.** Anvil models Kubernetes reconciliation as explicit state machines with TLA-style temporal logic. VeriSMo uses a two-layer approach (machine model + implementation).
- **Use `tracked` permissions for ownership transfer.** The memory allocator and VeriSMo use Verus's `tracked` variables (linear ghost state) to represent ownership of resources, checked by Rust's borrow checker.
- **Use `PointsTo` for raw pointer reasoning.** The allocator and VeriSMo demonstrate safe reasoning about raw pointers through permission tokens.
- **Verified NR shows the linearizability pattern**: convert a sequential data structure spec to a concurrent one via node replication, then verify the concurrent version.

### Structuring Large Verified Projects

- **Separate spec/proof from exec code.** Verdict and Vest use clean crate boundaries. vOSTD puts specs in a `specs/` directory.
- **Use ghost/tracked types at module boundaries.** Pass ghost state as function parameters to propagate invariants.
- **Stub complex dependencies.** vOSTD replaces complex unverified dependencies with stubs and functional specifications, refining them later.
- **Naming conventions**: vOSTD uses `axiom_` prefix for axiom fns and `lemma_` for proof fns.

### Dealing with Unsupported Rust Features

- **No async/await**: Model as state machines (Anvil).
- **No channels**: Model as abstract message-passing in ghost state.
- **No thread pools**: Model threads as abstract schedulers with fairness assumptions.
- **No standard collections (Vec, Box, etc.) in low-level code**: Use Verus's `Seq`, `Map`, and ghost equivalents in specs; hand-manage memory in exec code (see allocator).
- **Limited trait support**: VeriSMo notes that "manually-managed trait objects" were not supported. Check latest Verus for updates.
- **No `unsafe` in spec/proof mode**: All unsafe code must be in `exec` mode, wrapped with appropriate `requires`/`ensures` and `tracked` permissions.

### Proof Engineering Tips

- **Start with the spec, not the code.** Write `requires`/`ensures` first, then fill in the implementation.
- **Use `assert` liberally as proof hints.** Many projects use intermediate assertions to guide Z3.
- **Watch for SMT instability.** Use Mariposa to diagnose flaky proofs. Set `--rlimit` to bound Z3 resource usage.
- **Leverage vstd.** The verified standard library has lemmas for arithmetic, sequences, maps, sets — don't re-prove standard facts.
- **Use `verus-analyzer`** (https://github.com/verus-lang/verus-analyzer) for IDE support.
- **Format with `verusfmt`** (https://github.com/verus-lang/verusfmt) for consistent style.

______________________________________________________________________

## 5. Quick Reference: Repo → Domain Mapping

| Domain | Repo | Scale | Award |
|--------|------|-------|-------|
| Distributed KV store | `verus-lang/verified-ironkv` | Large | — |
| Kubernetes controllers | `anvil-verifier/anvil` | Large | OSDI'24 Best Paper |
| Memory allocator | `verus-lang/verified-memory-allocator` | 743+ fns | SOSP'24 Artifact |
| Node replication | `verus-lang/verified-node-replication` | Medium | — |
| OS kernel | `mars-research/atmosphere` | Large | — |
| OS memory mgmt | `TELOS-syslab/CortenMM-Artifact` | Large | SOSP'25 Best Paper |
| Page tables | `utaal/verified-nrkernel` | Medium | — |
| OS std library | `asterinas/vostd` | Large (ongoing) | — |
| Confidential VM security | `microsoft/verismo` | Large | OSDI'24 Best Paper |
| Crash-consistent storage | `microsoft/verified-storage` | Large | OSDI'25 Dist. Artifact |
| X.509 validation | `secure-foundations/verdict` | Large | — |
| Binary parsing/serialization | `secure-foundations/vest` | Medium | — |
| Security protocol compiler | `secure-foundations/owl` | Large | USENIX Sec'25 Dist. Artifact |
| Graph theory | `verified-graphs` (crates.io) | Small | — |
| Proof synthesis agent | `microsoft/verus-proof-synthesis` | 849 benchmarks | OOPSLA'25 Dist. Artifact |
| Verified code generation | `cmu-l3/alphaverus` | — | — |

______________________________________________________________________

*Last updated: March 2026. Source: https://verus-lang.github.io/verus/publications-and-projects/ plus additional searches.*
