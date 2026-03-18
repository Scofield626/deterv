# Concurrent `commit_effects` as an Exec API

Date: 2026-03-18

## 1. Problem

`commit_effects` (`framework/boundary.rs`) takes `&mut DepState` — a single
mutable ghost reference. Only one caller at a time. For the concurrent
execution path (design.tex §56-58), workers writing disjoint objects should
commit independently.

PoWER (OSDI'25) solved the analogous problem for KV stores: split per-key
ghost authority into `GhostVarAuth` (inside `AtomicInvariant`) and `GhostVar`
fragments (carried by operations). We adapt this for version-based
`commit_effects`.

## 2. Architecture

```
Sequential (current)                Concurrent (target)
────────────────────                ────────────────────
Coordinator holds &mut DepState     Workers hold per-object fragments
spawn(T1): head[A] += 1            T1: commit_one(&inv_A, frag_A)
spawn(T2): head[B] += 1            T2: commit_one(&inv_B, frag_B)
  (serialized)                        (parallel, no shared &mut)
```

Correctness: `lemma_advance_head_commutes` (already proved) shows disjoint
write sets commute.

## 3. Core Types

Three types, matching PoWER's per-key authority pattern. Each ghost object
has a direct concrete counterpart (the object's committed version).

```rust
use vstd::tokens::frac::{GhostVar, GhostVarAuth};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, OpenInvariantCredit};

/// Authoritative version inside the per-object invariant.
pub struct ObjVersionInner {
    pub tracked auth: GhostVarAuth<SeqNum>,
}

/// Invariant predicate: auth is well-located and version >= INITIAL_VERSION.
pub struct ObjVersionPred;
impl InvariantPredicate<(ObjId, int), ObjVersionInner> for ObjVersionPred {
    open spec fn inv(key: (ObjId, int), inner: ObjVersionInner) -> bool {
        inner.auth.id() == key.1 && inner.auth@.value >= INITIAL_VERSION
    }
}

pub type ObjInvariant = AtomicInvariant<(ObjId, int), ObjVersionInner, ObjVersionPred>;

/// Fragment carried by a task for one written object.
pub tracked struct WriteFrag {
    pub ghost obj: ObjId,
    pub ghost auth_id: int,          // ties to ObjInvariant.constant().1
    pub tracked frag: GhostVar<SeqNum>,
}
```

Initialization creates matched `(auth, frag)` pairs — one per object at
VDC init. The `auth` goes into an `ObjInvariant`; the `frag` flows through
the permit chain to whichever task writes that object next.

## 4. Exec API: `commit_one`

This is the central design contribution. Following PoWER and design.tex,
`commit_effects` is encoded as an **exec function** with ghost contract in
`requires`/`ensures`. The invariant open is internal — callers never touch
`OpenInvariantCredit` or `GhostVarAuth` directly.

```rust
/// Per-object version advance. Concurrent analog of commit_effects for one object.
/// Exec fn — ghost contract in requires/ensures, proof block inside.
pub fn commit_one(
    inv: &ObjInvariant,
    Tracked(write_frag): Tracked<WriteFrag>,
) -> (result: Tracked<WriteFrag>)
    requires
        write_frag.wf(),
        write_frag.auth_id == inv.constant().1,
        write_frag.version().value < u64::MAX,
    ensures
        result@.wf(),
        result@.obj == write_frag.obj,
        result@.auth_id == write_frag.auth_id,
        result@.version() == write_frag.version().next_spec(),
{
    let tracked credit = create_open_invariant_credit();
    let tracked WriteFrag { obj, auth_id, frag } = write_frag;
    let tracked mut frag = frag;
    proof {
        open_atomic_invariant_in_proof!(credit => inv => inner => {
            inner.auth.agree(&frag);
            inner.auth.update(&mut frag, frag@.next_spec());
        });
    }
    Tracked(WriteFrag { obj, auth_id, frag })
}
```

Key properties:

- **exec fn**, not proof fn — workers call this directly from exec code
- `OpenInvariantCredit` created internally — callers never manage credits
- `GhostVarAuth` never escapes — callers only see `WriteFrag`
- The fragment is consumed and returned advanced — linear, prevents double-advance
- No `&mut DepState` — no global serialization point

## 5. Multi-Object Commit

A task writing objects {A, B} calls `commit_one` for each:

```rust
/// Commit all written objects. Exec fn wrapping a loop of commit_one.
pub fn commit_effects_concurrent(
    invariants: &Vec<Arc<ObjInvariant>>,           // shared, one per written object
    Tracked(frags): Tracked<WriteFragList>,         // one fragment per written object
) -> (result: Tracked<WriteFragList>)               // advanced fragments
    requires
        frags.wf(),
        frags.no_overflow(),
        // each frag.auth_id matches corresponding invariant
    ensures
        result@.wf(),
        result@.objs() == frags.objs(),
        // each version advanced by 1
{
    // Loop over (invariant, fragment) pairs, calling commit_one for each.
    // Each call is independent — PoWER's per-key isolation.
}
```

The loop body calls `commit_one` and accumulates advanced fragments.
Order doesn't matter (`lemma_advance_head_commutes`). No alignment
specs, no credit lists — credits are created inside `commit_one`.

## 6. Worker Lifecycle

The full worker lifecycle is an exec fn matching design.tex:

```rust
fn concurrent_worker_lifecycle(
    write_set: &Vec<(ObjId, SeqNum)>,          // exec: task's write set
    invariants: &Vec<Arc<ObjInvariant>>,       // exec: per-object invariants
    Tracked(frags): Tracked<WriteFragList>,    // ghost: write fragments
    body: impl FnOnce(),
) -> (result: Tracked<WriteFragList>)          // ghost: advanced fragments
{
    wait_for_deps(write_set);                  // exec: block until deps resolved
    body();                                    // exec: task body (effects boundary)
    let tracked advanced = commit_effects_concurrent(invariants, Tracked(frags));
    signal_successors(write_set);              // exec: wake dependent tasks
    advanced
}
```

No `DepState`, no `Permit`, no `ConcurrentPermit`. The worker holds
only its write fragments and access to shared per-object invariants.

### Fragment transfer via signals

After commit, the advanced fragment (version v+1) transfers to the
successor task via the signal mechanism:

1. T1 calls `commit_one` → gets `WriteFrag` at v+1
1. T1 signals T2, transferring the fragment (trusted, via `TrustedNotify`)
1. T2 receives fragment after wait → uses it for its own commit

This is PoWER's fragment-through-lock pattern, adapted for signals.
Currently trusted (`external_body`); see §9.

## 7. Refinement

A separate proof (not per-commit) shows the concurrent path refines the
sequential `advance_head`:

```rust
/// Per-object fragment advances match advance_head applied to the snapshot.
proof fn lemma_advance_write_frags_refines_head(frags: WriteFragList)
    requires frags.wf(), frags.no_overflow(),
    ensures
        advance_write_frag_versions(frags) == advance_head(frags.versions(), frags.objs()),
```

This lemma + `lemma_advance_head_commutes` (existing) proves that any
interleaving of concurrent `commit_one` calls across workers produces the
same result as sequential `commit_effects` in reference order.

The `&mut DepState` exists only in this refinement theorem — not in the
worker path.

## 8. What's Pruned (vs. previous design)

The prior implementation introduced **39 public items** across 6 files.
Per the coding style guide ("simplicity is mandatory", "ghost state should
mirror concrete state directly", "do not widen genericity without an
immediate need"):

| Removed | Reason (coding style rule) |
|---------|--------------------------|
| `DependencyLinearizer` trait, `NoopLinearizer` | One call site, premature genericity |
| `CompletionList<C>`, `ConcurrentCommitResult<C>` | Existed only for linearizer |
| `ConcurrentPermit` | Translation layer duplicating `Permit` metadata |
| `ObjAuthorityList`, `OpenInvariantCreditList` | Internal to exec fn — callers don't manage these |
| `aligned_write_frags_and_authorities` + lemma | Gone with triple-list alignment |
| `concurrent_commit_and_prove` | Takes `&mut DepState` — re-introduces global serialization |
| `ConcurrentCommitProof`, bridge specs | Witness struct repackaging existing data |
| `concurrent_permit_matches_*`, `write_frags_match_head` | Translation specs for dropped `ConcurrentPermit` |

**Target: ~12 public items** (3 types, 1 type alias, 2 exec fns, 2 spec fns,
2 proof fns, 1 init fn, 1 trusted adapter).

## 9. Trust Surface

| Item | Trust | Notes |
|------|-------|-------|
| `commit_one` | **Verified** | Per-object invariant open + agree + update |
| `commit_effects_concurrent` | **Verified** | Loop of commit_one |
| `lemma_advance_write_frags_refines_head` | **Verified** | Refinement |
| Signal fragment transfer | **Trusted** | `TrustedNotify` `external_body` |
| `wait_for_deps` / `signal_successors` | **Trusted** | Existing trusted substrate |

Signal trust reduction (modeling signals as `AtomicInvariant<Option<WriteFrag>>`,
PoWER's `OpPerm` + `tracked_unwrap` pattern) is a future improvement, not a
prerequisite.

## 10. PoWER Mapping

| PoWER pattern | Our adaptation |
|---------------|----------------|
| `GhostVar`/`GhostVarAuth` split | `WriteFrag` (frag) + `ObjVersionInner` (auth in invariant) |
| Exec API with ghost contract | `commit_one` exec fn with `Tracked<WriteFrag>` |
| `OpenInvariantCredit` bridge | Created inside `commit_one` — internal |
| `only_key_matters` isolation | `lemma_advance_head_commutes` (existing) |
| `OpPerm` + `tracked_unwrap` | Deferred: signal trust reduction |
| `MutatingLinearizer` | Deferred: add when a caller needs it |

## 11. Implementation Plan

### Phase 1: Exec commit API (~150 lines)

Deliverables:

- Slim `framework/concurrent_ghost.rs`: 3 types + `WriteFrag` + `WriteFragList` + init
- `framework/concurrent_boundary.rs`: `commit_one` (exec fn) + `commit_effects_concurrent` (exec fn, loop)
- `framework/concurrent_refinement.rs`: `lemma_advance_write_frags_refines_head`

### Phase 2: Worker integration (~100 lines)

Deliverables:

- `sync/concurrent/worker.rs`: `concurrent_worker_lifecycle` exec fn
- `sync/concurrent/runtime.rs`: trusted adapter for signal fragment transfer

### Phase 3 (deferred): Extensions

- `DependencyLinearizer` callback trait — add when a caller needs it
- Signal trust reduction — model `TrustedNotify` as `AtomicInvariant<Option<WriteFrag>>`
