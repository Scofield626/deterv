# Plan: Bind the Abstract Head to the Runtime via `ConcurrentRtState`

> The [archive index](README.md) maps the former controller files to current modules.
> Historical record: the design and verification status below describe an earlier implementation.
> See [the runtime contract](../../framework/spec/runtime.rs) for the result that supersedes `theorem_runtime_re_count`.
> The [trust inventory](../verus-tcb.md) and [task contract](../task-semantics.md) list the assumptions about shared storage.

**Status:** design plan (not yet implemented).
**Date:** 2026-06-04.
**Kind:** incremental retrofit — reuses today's `GhostVarAuth`/`AtomicInvariant`/
`WritePermit` machinery. This is the lightweight "option (i)"; the heavier
tokenized-SM rewrite is `docs/archive/tokenized-gsm-plan.md` (this plan is
forward-compatible with it).

______________________________________________________________________

## Why we're doing this (the motivation, plainly)

Today the determinism theorem proves "the runtime's final state equals running
the tasks one-at-a-time" — but it reads the runtime's final per-object versions
out of a **map handed to it as an assumption**. `theorem_runtime_refines_sequential`
(`framework/refinement.rs:504`) takes `terminal_permits: Map<ObjId, WritePermit>`
as a *free ghost argument* and builds the abstract head from it via
`harvested_head` (`refinement.rs:472`).

That's like proving "the cache is coherent" by *assuming the cache contents* and
then checking they match memory. Nothing ties that assumed map to what the
machine actually did — you could hand the theorem any map and it would still
"prove" determinism. The math is valid; the *connection to the running system is
missing*. (Background: `docs/archive/end-to-end-refinement.md`, "premise 6"; and the session
notes in `docs/references/node-replication-refinement.md` on how NR anchors its abstract
state to ghost tokens the executable actually holds.)

**The fix:** have the dispatcher *actually hold* the real per-object version
tokens (the "batons"), and define the abstract head as a **read-out of those held
tokens** instead of an assumed map. Then the theorem reasons about the real final
versions, anchored to the run — not a make-believe map.

Two pieces, in order:

1. **Add `terminal_permits` to `ConcurrentRtState`** — the dispatcher's held
   batons.
1. **Connect the head** — make the abstract `head` a projection of
   `ConcurrentRtState`, and feed *that* to the theorem.

______________________________________________________________________

## Background: what a baton is, and why holding it matters

A `WritePermit` (`framework/concurrent_ghost.rs:33`) wraps one
`tracked GhostVar<SeqNum>` — a single linear fragment of object `obj`'s version
authority. Picture it as a **baton** in a relay:

- exactly **one per object**, minted at init at `INITIAL_VERSION`
  (`init_obj_invariant`, `concurrent_ghost.rs:117`);
- each writing task runs one leg: `wait_and_take` the baton (`task.rs:524`) →
  `commit_one` bumps it `+1` (`concurrent_boundary.rs:41`) → `publish` it to the
  next cell (`task.rs:668`);
- after the last writer, the baton rests in the **terminal cell**
  `(obj, final)`, where `final = INITIAL + write_count(obj)`. The runtime already
  knows `final` — it's `registered_view[obj]` (`vdc_exec.rs:111`).

Why hold the baton instead of just reading the authority inside the invariant?
Because the authority lives *inside* a shared `AtomicInvariant` and is
**existentially hidden** from the outside (the invariant only certifies the
static predicate `>= INITIAL`, `concurrent_ghost.rs:22-27`). Holding the baton is
the *only* way to (a) **read** `obj`'s concrete final version (via `agree`) and
(b) prove it's **final** — you own the unique baton, so nobody can advance it
anymore. A baton is a `tracked` resource: it **cannot be fabricated**, so holding
it is proof it came from the real run. (Full reasoning: the session's "why
terminal permits" discussion.)

______________________________________________________________________

## Part 1 — add `terminal_permits` to `ConcurrentRtState`

`ConcurrentRtState` (`verified/pes/spec.rs:24`) already owns the per-object
invariants and is already threaded through the runtime as a tracked value
(`spawn_task_verified_concurrent`, `task.rs:684`). Make it also the holder of the
batons:

```rust
pub struct ConcurrentRtState {
    pub invariants:       Tracked<Map<ObjId, Arc<ObjInvariant>>>,   // existing: authority homes
    pub terminal_permits: Tracked<Map<ObjId, WritePermit>>,          // NEW: held batons
}
```

Extend `wf()` (`state.rs:29`) so each held baton is provably tied to its object's
invariant — this is what lets `agree` connect a baton's number to the authority:

```rust
pub open spec fn wf(self) -> bool {
    &&& (forall|obj| self.invariants@.contains_key(obj)
            ==> self.invariants@[obj].constant().0 == obj)               // existing
    &&& (forall|obj| self.terminal_permits@.contains_key(obj) ==> {       // NEW
            &&& self.terminal_permits@[obj].wf()
            &&& self.terminal_permits@[obj].obj == obj
            &&& self.invariants@.contains_key(obj)
            &&& self.terminal_permits@[obj].auth_id == self.invariants@[obj].constant().1
        })
}
```

**Acquisition — how `terminal_permits` gets populated soundly.** The terminal
cell's `take_cap` is never consumed by a scheduled task. The dispatcher:

1. **retains** each object's terminal `take_cap` (the cap of the last cell it
   built for `obj`, i.e. slot `(obj, registered_view[obj])`); and
1. **after `join`** (all workers returned, quiescence) **withdraws** the baton
   from the terminal cell using that retained cap.

This withdraw is **sequential** — it runs after the pool drains, with no worker
racing for that cell — so it is a plain verified `AuthorityProtocol::take`
(`verified/pes/authority_protocol.rs:116`) using a cap held since allocation,
**not** the trusted concurrent `wait_and_take`. That is the crucial property:
**the harvest adds no new trusted boundary.** (`wait_and_take` stays
`external_body` only for the racing mid-relay handoffs between workers.)

______________________________________________________________________

## Part 2 — connect the head

Define the abstract head as a **projection** of `ConcurrentRtState`:

```rust
impl ConcurrentRtState {
    pub open spec fn head(self) -> Map<ObjId, SeqNum> {
        Map::new(
            |obj| self.terminal_permits@.contains_key(obj),
            |obj| self.terminal_permits@[obj].version(),
        )
    }
}
```

`head()` is a *pure read-out of the held batons* — no `agree`, no invariant-open
needed to *define* it. Then re-type the theorem to consume the held state and
project, instead of taking a free map:

```rust
pub proof fn theorem_runtime_refines_sequential(
    tracked conc_state: &ConcurrentRtState,    // HELD, not a free Map
    completed_tasks:    Set<TaskId>,
    log:                Seq<Transaction>,
)
    requires
        conc_state.wf(),
        log_well_formed(log),
        completed_tasks == log_task_ids(log),
        // per-object version premise, now about HELD batons:
        forall|obj| conc_state.terminal_permits@.contains_key(obj)
            ==> conc_state.terminal_permits@[obj].version().value
                == INITIAL_VERSION + write_count(log, obj),
        forall|obj| write_count(log, obj) > 0
            ==> conc_state.terminal_permits@.contains_key(obj),
        …                                       // overflow + well-formedness as today
    ensures
        abstraction(DepState { head: conc_state.head(), completed_tasks })
            == sequential_execution(log),
{ … }
```

`harvested_head` / `harvested_dep_state` (`refinement.rs:472-485`) collapse into
`conc_state.head()`; the proof body is the same algebra already written, now over
a held map rather than a free one.

**Map-assembly lemma (the "glue").** Prove that `head()`'s per-object entries are
the values you'd get by `agree` against each authority — trivial given `wf()`:
`head()` is one `Map::new` over the held batons, so per-object facts compose by
extensionality (the same reasoning the current `harvested_head` lemmas use). This
is only needed if you reconcile `head()` with the in-invariant authority; the
determinism conclusion itself runs off `head()` + the per-object premise directly.

______________________________________________________________________

## Phases (each compiles + verifies on its own)

**Phase 1 — grow `ConcurrentRtState` (pure ghost, no behavior change).**

- Add `terminal_permits` field + `head()` + extended `wf()`. Update the
  constructor (`init_concurrent_state_rec`, `state.rs:70`) to start with
  `terminal_permits` empty.
- *Risk:* low. Touches no exec path. Field unused yet.

**Phase 2 — re-anchor the theorem (proof-only).**

- Re-type `theorem_runtime_refines_sequential` to take `&ConcurrentRtState` and
  project `head()`; restate the per-object premise about held batons; prove the
  map-assembly lemma; delete `harvested_head`/`harvested_dep_state`.
- *Effect:* the binding is now sound *for whatever populates* `terminal_permits`.
  The "free map" hole is closed.
- *Risk:* low/medium — mechanical reshaping of an existing proof.

**Phase 3 — acquisition (the runtime wiring).**

- Retain terminal `take_cap`s at cell-chain allocation; after `join`, run the
  sequential withdraw to populate `conc_state.terminal_permits`. Thread
  `conc_state` to the harvest point.
- *Effect:* `terminal_permits` is now provably the real terminal batons; the
  per-object premise is discharged from the run (modulo the completeness fact —
  see honesty note).
- *Risk:* medium — touches VDC registration / cell allocation and the join path.

**Phase 4 — optional cleanup.**

- Remove any remaining free-map entry points; fold `head()` into the public API.

______________________________________________________________________

## What this closes, and what it deliberately doesn't (honesty note)

- **Closes — the aggregate binding.** After Phase 2, the abstract `head` is a
  function of ghost the dispatcher provably *holds*; it can no longer be an
  assumed map. This is the "anchor the abstract state to the run" property (Edge 1
  in the session's terms).
- **Does NOT close — completeness.** Holding `terminal_permits[obj]` proves it's
  *a* committed version of `obj`; that it is the *final* one (`== INITIAL + write_count`) is the per-object quiescence fact, supplied by Phase 3's retained
  cap + post-`join` withdraw. The remaining premise — that the run processed
  exactly the tasks in `log` — stays an explicit premise / trusted-`join`-backed
  fact, as today. We are tightening *how the head is obtained*, not claiming the
  liveness/completeness of the run.
- **Object values** remain out of scope (`store.apply` is `external_body`); this
  is version / commit-order determinism.

______________________________________________________________________

## TCB impact

- **No new trust.** The harvest withdraw is a *verified* sequential
  `AuthorityProtocol::take` with a retained cap — not `wait_and_take`. No new
  `external_body` / `assume` / `assume_specification`.
- **Unchanged trusted boundary:** `TrustedNotify` (mid-relay handoff ordering),
  `TrustedPool` (`join`), `store.apply`. We change *what the dispatcher keeps*
  (batons it already had the right to), not how threads synchronize.

______________________________________________________________________

## Risks / things to audit

- **R1 — knowing the terminal slot.** Acquisition needs "slot
  `(obj, registered_view[obj])` is terminal at the harvest point." Confirm
  `registered_view` is stable once spawning stops and that the dispatcher holds
  that slot's `take_cap` (VDC registration audit, `vdc_exec.rs`).
- **R2 — threading `conc_state`** to the post-`join` harvest site without
  disturbing `spawn_task_verified_concurrent`'s existing `&mut ConcurrentRtState`
  contract (`task.rs:684`).
- **R3 — `agree` needs an open credit.** `head()` itself is credit-free (pure
  projection). Only the optional map-assembly-vs-authority reconciliation uses
  `lemma_permits_agree_on_authority` (`concurrent_boundary.rs:80`), which needs an
  `OpenInvariantCredit` — allocate it at the (exec) harvest site, as `commit_one`
  does.
- **R4 — empty/partial runs.** Objects never written have no baton; `head()`
  omits them and `head_version` falls back to `INITIAL` — matches
  `sequential_execution`. Confirm the `write_count(obj) > 0 ==> contains_key(obj)`
  coverage premise lines up with what acquisition actually retains.

______________________________________________________________________

## Relationship to the tokenized-SM plan

This retrofit keeps `GhostVarAuth` + `AtomicInvariant` and binds the head *by
hand* (held batons + `wf` + projection). `docs/archive/tokenized-gsm-plan.md` instead makes
the version map a `tokenized_state_machine!`, where the held token *is* the value
and the binding is *generated* (and the invariant/`GhostVarAuth` disappear).
`head()` is the same projection in both worlds, so doing this retrofit first is a
safe, forward-compatible step toward the full SM later.
