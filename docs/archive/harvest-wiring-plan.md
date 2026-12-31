# Harvest-Wiring Plan (Option B): make the terminal-permit harvest literally true

> The [archive index](README.md) maps the former controller files to current modules.
> Historical record: the design and verification status below describe an earlier implementation.
> See [the runtime contract](../../framework/spec/runtime.rs) for the result that supersedes `theorem_runtime_re_count`.
> The [trust inventory](../verus-tcb.md) and [task contract](../task-semantics.md) list the assumptions about shared storage.

**Status:** plan only.
**Date:** 2026-06-04.
**Goal:** make `theorem_runtime_refines_sequential`
(`framework/refinement.rs`) consume a **real tracked terminal `WritePermit` per
object**, read out of live runtime state, instead of taking permit *values* as a
ghost premise. Success = the "terminal permits assumed" gap is closed **with no
new trust**.

This is the follow-up to the
[Implementation outcome](end-to-end-refinement.md#implementation-outcome): today the
harvest is two disconnected pieces — a verified agreement kernel
(`lemma_permits_agree_on_authority`, `framework/concurrent_boundary.rs`) that is
never called, plus a top theorem that takes the terminal permit *values* as a
non-`tracked` ghost `Map`. It does **not** read anything out of the live runtime.

______________________________________________________________________

## The obstacle (why this is not just wiring)

Three facts, each confirmed against the code:

1. **The cells freeze their SM and fabricate permits.** `AuthorityCell` stores
   `ai: Tracked<AuthorityInstance>` but its own doc says it "is never accessed
   after creation"; `publish_permit` / `wait_and_take` are `external_body`, and
   `wait_and_take` returns `Tracked::assume_new()`
   (`verified/pes/authority_cell.rs:90,115-128`). So each cell's phase stays
   `Pending` forever and permits are conjured, not moved through verified
   transitions. The verified `AuthorityInstance::take`
   (`verified/pes/authority_protocol.rs:247-263`) requires `phase == Ready`, which
   never holds on a frozen cell — so a verified terminal withdraw is **not
   reachable today**.

1. **The terminal `take_cap` exists but is stranded.** In
   `register_handles_primitive` each task takes the *prior* cell's `take_cap` and
   the *next* cell's `publish_cap` (`vdc_exec.rs:317,343`). The
   terminal cell `(o, v_final)` is created as some task's "next" cell; no task
   ever registers it as a "prior", so its `take_cap` is left `Some` in the DashMap
   entry, unused. Retrieving it is sequential bookkeeping — but inert until #1 is
   fixed.

1. **Tracked state cannot cross the worker→dispatcher boundary for free.** The
   terminal permit is produced by the last writer *on a worker thread*. Reaching
   the dispatcher means crossing either the cell handoff (`external_body`) or the
   pool join (`PoolHandle::join` is `assume_specification`). The
   `GhostVar`/`GhostVarAuth` pair is whole here (commit_one's `update` needs the
   full fraction, `framework/concurrent_boundary.rs:60`), so the dispatcher cannot
   pre-hold a witness fragment either. **Some thread-crossing boundary must become
   verified.**

So Option B's real core is the repo's already-listed open work —
*"Replace the TrustedNotify ordering assumption in `wait_and_take`"*
(`docs/verus-tcb.md`, "Open trust-reduction work"). There is no purely-mechanical
wiring that avoids it.

______________________________________________________________________

## Architecture decision

Reuse the existing `AuthorityProtocol` SM — it already has
`storage_option authority` + a `take` transition designed for exactly this. The
work is making the cell **actually step** that SM instead of freezing it, with the
SM tokens carried *through* the synchronization primitive rather than sitting
beside it as a dead field. (A second route — change the authority to a monotone
counter with persistent reader snapshots — was considered and rejected: getting
the exact final value still needs either an invariant-open witness the dispatcher
can't durably hold, or the same post-join completion accounting, so it does not
dodge obstacle #3.)

______________________________________________________________________

## Phases

Each phase verifies and commits on its own; Verus stays green throughout.

### P0 — make `terminal_permits` tracked + invoke the kernel (framework only, low risk)

- Change `theorem_runtime_refines_sequential` to take
  `tracked terminal_permits: Map<ObjId, WritePermit>` plus the live invariants
  (`Map<ObjId, Arc<ObjInvariant>>`), and actually **call**
  `lemma_permits_agree_on_authority` per object to derive
  `head[o] == authoritative committed version` rather than defining `head` from
  bare permit values.
- This closes the "kernel is never called" gap and pins the exact interface the
  runtime must supply downstream.
- **Strictly improves today's proof even if later phases never land**, so do this
  first regardless.
- Risk: low; pure `framework/`.

### P1 — retain terminal take-caps in `ConcurrentRtState` (low–medium)

- Add `Tracked<Map<ObjId, AuthorityProtocol::take_cap>>` to `ConcurrentRtState`
  (`verified/pes/spec.rs:24`).
- Populate it from the stranded terminal-cell `take_cap`s (obstacle #2) at
  end-of-registration, with well-formedness tying each cap's `instance_id` to the
  object's terminal cell.
- Inert until P2, but cheap and self-contained.

### P2 — verified blocking handoff (the hard prerequisite)

- Re-architect `AuthorityCell` so the SM is genuinely stepped:
  - `publish_permit` runs `ai.publish(pub_cap, permit)` — deposit into
    `storage_option`, phase `Pending → Ready` — *before* the notify.
  - `wait_and_take`, after the signal, runs `ai.take(take_cap)` and returns the
    **real** deposited permit (no `assume_new`).
- The instance/tokens must live behind a Verus-verified synchronization cell
  (atomic- or lock-with-ghost) so ownership transfers across threads; the
  `TrustedNotify` is demoted to a liveness signal whose ordering is no longer
  load-bearing for the permit's identity.
- This is the standing open trust-reduction: effectively "verify a Mutex+Condvar
  one-shot handoff in Verus", analogous to NR's `CyclicBuffer`-style verified
  transfer. **High / research-grade.**

### P3 — terminal withdraw after join (medium, once P2 lands)

- After `join`, the terminal cell is in `Ready` (the last writer published). The
  dispatcher uses its retained terminal `take_cap` (P1) to run the **verified**
  `AuthorityInstance::take` — a sequential, race-free withdraw — yielding the real
  terminal `WritePermit` per object.

### P4 — close the loop (medium)

- Feed the tracked terminal permits (P3) into the P0 theorem. The "terminal
  permits assumed" premise becomes a derived fact about the live runtime.

______________________________________________________________________

## What this buys / does not buy

- **Removes:** the assumption that the dispatcher holds the terminal permits — the
  harvest becomes a real read-out from live state. **Bonus:** P2 retires the
  `TrustedNotify`-ordering trust in `wait_and_take`, a genuine TCB reduction.
- **Does NOT remove:** the runtime↔log correspondence
  (`permit.version() == INITIAL + write_count(log, o)`, premise 5 of the top
  theorem). That still has no carrier — the runtime materializes no
  `Seq<Transaction>` — and is the separate "thread a log through the exec API"
  project (see end-to-end-refinement.md → Implementation outcome → future work).

______________________________________________________________________

## Effort / risk and fallback

- **P0–P1:** a day or two, safe.
- **P2:** the project — possibly a week-plus, and may need a new verified
  synchronization abstraction. Scope it as its own milestone (it is the repo's
  standing open trust-reduction item).
- **P3–P4:** mechanical once P2 lands.

**Recommendation:** land P0 now (strictly better, de-risks the interface), do P1
as cheap bookkeeping, and treat P2 as a separate milestone.

**Explicit fallback if P2 is out of budget:** a single, clearly-labeled trusted
`harvest_terminal_permits` boundary whose postcondition is the harvest fact. Note
this *adds* one trusted operation, contrary to the no-new-trust goal — a
deliberate tradeoff, not a free win, and strictly worse than P2.
