# verified_rt Design Specification

Deterministic concurrent execution runtime verified in Verus.

## 1. Purpose

`verified_rt` is the verified implementation of the deterministic-execution
framework described in `design.tex`. It uses OS threads, a fixed-size thread
pool, and one-shot blocking signals instead of async/await primitives, making
the exec code visible to the Verus verifier.

The point is not to verify `std::thread` or channels. The point is to make the
runtime structure inspectable enough that Verus can check the correspondence
between:

- the concrete exec lifecycle: register → wait → body → signal
- the ghost lifecycle: `register_task` → `all_deps_resolved` → `commit_effects` → successor wakeup

## 2. Proof Architecture

### Layered refinement diagram

```
┌─────────────────────────────────────────────────────────────────────┐
│                     DETERMINISM THEOREM                             │
│  "concurrent ghost state = sequential reference execution"          │
│  refinement.rs: lifting_lemma, determinism_theorem                  │
├─────────────────────────────────────────────────────────────────────┤
│                                                                     │
│  L0  FRAMEWORK CONTRACT (reusable, runtime-independent)             │
│  ┌───────────────────────────────────────────────────────────────┐  │
│  │  Spec:   DepState, Permit, resolved(s, obj, ver)              │  │
│  │  Contract: commit_effects(dep_state, permit)                  │  │
│  │    pre:  ∀ (obj,ver) ∈ permit.deps. resolved(dep_state,obj,ver)│  │
│  │    post: ∀ obj ∈ permit.writes. head[obj] = old(head[obj]) + 1│  │
│  │  Theorem: per-object monotonic advancement → global refinement │  │
│  └───────────────────────────────────────────────────────────────┘  │
│                              ▲                                      │
│                              │ instantiates                         │
│  L1  PESSIMISTIC PROTOCOL (reusable within pessimistic control)     │
│  ┌───────────────────────────────────────────────────────────────┐  │
│  │  Ghost:  DepController (per-object registered version tracker) │  │
│  │  Lemma:  register_task preserves controller_inv               │  │
│  │  Lemma:  commit_and_prove wraps commit_effects + proof token  │  │
│  │  Inv:    controller_inv(ctrl, dep_state)                      │  │
│  │          — registered versions ≥ head versions                │  │
│  └───────────────────────────────────────────────────────────────┘  │
│                              ▲                                      │
│                              │ refines via simulation               │
│  L2  RUNTIME REFINEMENT (specific to verified_rt)                   │
│  ┌───────────────────────────────────────────────────────────────┐  │
│  │  Simulation lemma: simulate_verified_rt_worker                │  │
│  │    "register → wait → commit → signal refines L1 protocol"   │  │
│  │                                                               │  │
│  │  Signal-fact protocol: SignalFactSM + SignalFactCtx           │  │
│  │    — persistent committed facts for waited-dep resolution     │  │
│  │    — eliminates trusted await-to-resolved bridge              │  │
│  │                                                               │  │
│  │  Registration model: register_task_model_with_witnesses       │  │
│  │    — links exec slot table to ghost Permit + DepController    │  │
│  │    — produces WaitWitness (dep meaning) + SignalObligation    │  │
│  │                                                               │  │
│  │  Dep resolution path (two cases):                             │  │
│  │    initial ver:     directly from dep_state.head              │  │
│  │    non-initial ver: from SignalFactCtx committed summary      │  │
│  └───────────────────────────────────────────────────────────────┘  │
│                              ▲                                      │
│                              │ structural correspondence (trusted)  │
│  L3  TRUSTED EXEC SUBSTRATE                                        │
│  ┌───────────────────────────────────────────────────────────────┐  │
│  │  spawn_task_verified:  register → submit to pool              │  │
│  │  run_registered_task:  wait → cleanup → body() → signal      │  │
│  │  VerifiedPool:         crossbeam-channel thread pool          │  │
│  │  VerifiedVdc:          DashMap-backed slot table              │  │
│  │  VerifiedNotify:       Mutex+Condvar one-shot signal          │  │
│  └───────────────────────────────────────────────────────────────┘  │
│                                                                     │
└─────────────────────────────────────────────────────────────────────┘
```

### How the layers compose

1. **L0** defines what determinism means: `commit_effects` advances
   per-object versions monotonically; the lifting lemma shows this equals
   sequential execution.

1. **L1** instantiates L0 for pessimistic scheduling: a `DepController`
   tracks registered versions, `register_task` constructs the right `Permit`,
   and `commit_and_prove` wraps `commit_effects` with a `CommitProof` token.

1. **L2** proves that `verified_rt`'s concrete worker lifecycle refines L1.
   The simulation lemma (`simulate_verified_rt_worker`) performs the ghost
   lifecycle steps in the same order as the exec worker and shows all
   preconditions hold. The signal-fact protocol provides persistent
   committed facts so that waited dependencies can be resolved without a
   trusted bridge.

1. **L3** is the exec shell. Ghost state is erased at runtime (`Tracked<T>`
   = `PhantomData<T>`). The five-line worker body (`wait → cleanup → body → signal`) structurally mirrors the simulation lemma. This correspondence
   is trusted but trivially auditable.

### Trust model

The boundary between verified and trusted is deliberate:

| What | Trust status | Justification |
|------|-------------|---------------|
| L0 framework contract | **verified** | Verus checks all specs, pre/postconditions, and the refinement theorem |
| L1 protocol invariants | **verified** | Verus checks `controller_inv` preservation across register + commit |
| L2 simulation lemma | **verified** | Verus checks that the ghost worker lifecycle satisfies L1 |
| L2 signal-fact protocol | **verified** | Tokenized state machine with machine-checked invariant preservation |
| L3 exec↔simulation correspondence | **trusted** | 5-line worker body visibly follows same order as simulation |
| L3 blocking primitives | **trusted** | `std::sync::Mutex`, `Condvar`, `crossbeam-channel`, `DashMap` |
| User-supplied task body | **orthogonal** | Opaque to the protocol; determinism is about ordering, not content |

This matches the standard Verus systems pattern (IronKV, Anvil, verified-node-replication):
verify the ghost protocol end-to-end, trust the OS/concurrency substrate.

### Key proof obligations discharged

| Obligation | Where discharged | Method |
|-----------|-----------------|--------|
| Per-object monotonic head advancement | L0 `commit_effects` | Linear `Permit` consumed; head bumped by +1 per written object |
| No double-commit | L0 `commit_effects` | `Permit` is linear (consumed once) |
| Dependencies resolved before commit | L2 simulation lemma | Two-case split: initial from `dep_state.head`, non-initial from `SignalFactCtx` |
| Registration matches protocol model | L2 `register_task_model_with_witnesses` | Links exec slot indices to ghost `Permit.deps` and `Permit.writes` |
| Signal obligations match commit proof | L2 `lemma_commit_proof_matches_signal_obligations` | Successor version from commit = registered version + 1 |
| Controller invariant preserved | L1 `lemma_commit_preserves_controller_inv` | After commit, registered ≥ new head for all objects |
| Global determinism | L0 `determinism_theorem` | Lifting lemma: per-object correctness → `abstraction(ghost) = sequential(log)` |

### Dependency resolution: the two-case split

The signal-fact protocol is the key innovation that eliminates the need for a
trusted await-to-resolved bridge:

```
Dependency (obj, ver) in Permit.deps
         │
         ├─ ver = INITIAL_VERSION
         │   └─ resolved directly from dep_state.head
         │      (initial_obj_versions_resolved)
         │
         └─ ver > INITIAL_VERSION
             └─ resolved from SignalFactCtx.committed_keys
                (predecessor recorded committed fact after its commit)
                (signal_fact_ctx_covers_non_initial_obj_versions)
```

Both cases feed into `lemma_verified_rt_signal_fact_ctx_resolve_permit`, which
derives `all_deps_resolved(dep_state, permit)` — the precondition for
`commit_effects`.

## 3. Concrete Task Lifecycle

Every task follows the same shape:

```
Coordinator (sequential)          Worker (concurrent, on pool thread)
─────────────────────────         ──────────────────────────────────
spawn_task_verified:
  1. register in VDC slot table
  2. submit closure to pool  ───→  run_registered_task:
                                     3. wait on predecessor signals
                                     4. cleanup spent slots
                                     5. execute body()
                                     6. signal successor slots
```

The simulation lemma proves the ghost version of steps 1–6 satisfies the L1
protocol. The exec version follows the same structure with ghost state erased.

## 4. Public API Surface

| Item | Description |
|------|-------------|
| `VerifiedPool`, `PoolHandle<T>` | Thread pool + join handle |
| `VerifiedNotify` | One-shot blocking signal |
| `VerifiedVdc`, `VerifiedVdcState`, `TaskSpec` | Slot controller, tracked ghost state, normalized task input |
| `spawn_task_verified` | Single public spawn entrypoint |

Internal proof machinery (`WaitWitness`, `SignalObligation`, `SignalFactCtx`,
`DepController`, `CommitProof`, simulation lemma) is not part of the public API.

## 5. Verification Status

- **86 verified, 0 errors** (Verus)
- **22 tests passing** (cargo test)
- **14 `external_body`**, 2 `external`, 2 `assume_specification` in `verified_rt/`

### Trusted footprint breakdown

| Component | Trusted pieces | Reason |
|-----------|---------------|--------|
| `pool.rs` | 2 `external_body`, 2 `external`, 2 `assume_specification` | `crossbeam-channel` + `std::thread` |
| `vdc/vdc_exec.rs` | 6 `external_body` | `DashMap` slot table |
| `task.rs` | 1 `external_body` | Opaque user closure |
| `signal.rs` | 4 `external_body` | `Mutex` + `Condvar` blocking |

### Running verification

```bash
scripts/verus-check.sh
```

## 6. What the Paper Claims vs. What Is Verified

`design.tex` presents `commit_effects` as the central boundary contract.
Since `commit_effects` is a `proof fn` (ghost state is erased at runtime),
the connection between the ghost commit and the concrete worker execution
is established by the simulation lemma. The structural correspondence
between the simulation and the exec worker is trusted but trivially
auditable — the worker body is five lines that visibly follow the same
register → wait → body → signal order.

This is the standard Verus verification pattern: the ghost protocol is
verified end-to-end, and the trusted gap is the correspondence between
the ghost model and the exec substrate. `design.tex` line 58 already
acknowledges this: "the runtime resolution mechanism (blocking or
validation) is trusted but unverified."
