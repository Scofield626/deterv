# NOTES — Mechanizing "concurrent runtime ⇒ sequential_execution(log)"

Working log for the overnight refinement-mechanization task. Follows
`docs/REFINEMENT_PLAN.md` with the four corrections from the goal. Verus must be
green at every commit; the TCB (`docs/verus-tcb.md`) must not grow.

## Baseline (start of session, 2026-06-03)

- `./scripts/verus-check.sh` → **76 verified, 0 errors**. Green.
- Git branch `verus`. Only commits, never push (ground rule 4).

## Verification of the plan's findings (ground rule 2)

All `file:line` claims I rely on were checked against the actual code:

| Claim | Plan ref | Verified? |
|---|---|---|
| `advance_head` pointwise per object | boundary.rs:27-37 | ✅ exact |
| `commit_one` agree+update under AtomicInvariant | concurrent_boundary.rs:39-64 | ✅ exact |
| `ObjVersionPred.inv = auth.id()==key.1 && auth@.value>=INITIAL` | concurrent_ghost.rs:22-27 | ✅ exact |
| L1 `lemma_advance_write_permits_refines_head`, **zero callers** | concurrent_refinement.rs:21 | ✅ exact; grep confirms no caller |
| L2 `lemma_inductive_n_tasks` discharges `per_object_version_correct` from `valid_execution_trace` | refinement.rs:367 | ✅ exact |
| `theorem_deterministic_execution` has 2 undischarged hypotheses | refinement.rs:126 | ✅ exact |
| `lemma_sequential_step_get_version` | sequential_model.rs:153 | ✅ exact |
| `AuthorityProtocol` one-shot SM, take/publish caps consumed once | authority_protocol.rs:49-189 | ✅ exact |
| `wait_and_take`/`publish_permit` external_body | authority_cell.rs:90,115 | ✅ exact |

### The `[UNVERIFIED]` VDC fact — RESOLVED: **NOT exposed, and not exposable without new trust**

The plan's single genuinely-open obligation is the *sequential* fact
`chain_length(obj) == write_count(obj, log)` (Phase 2 risk ii), to be confirmed
by a `vdc/vdc_model.rs` audit.

**Audit result (decisive):** `Transaction`, `write_count`, and `chain_length`
appear **nowhere** in `verified_rt/` (grep, whole tree). The runtime **never
materializes a `Seq<Transaction>` log.** `log: Seq<Transaction>` exists *only* in
`framework/sequential_model.rs` and `framework/refinement.rs` — it is a pure
spec artifact.

What the VDC actually tracks (`vdc/vdc_model.rs`):

- `TrustedVdc::registered_view() : Map<ObjId, SeqNum>` (`uninterp spec`, trusted).
- Per *registration*, `registered_view_after_verified_rt_registration` advances
  the registered version of each written object by `next_spec` (+1)
  (vdc_model.rs:296-319). So the VDC *does* count per-object registrations.

But there is **no spec, anywhere, relating the VDC's per-object registration
count to `write_count(obj, log)` for a `Seq<Transaction> log`**, because no
`Seq<Transaction>` is ever produced from the runtime. The "log" is the abstract
reference order; the runtime is a distributed per-object counter with no global
log object.

**Consequence for correction A (the crux harvest):** correction A can make
`authority value == INITIAL + commit_count` a *theorem* (counted `ObjVersionPred`),
i.e. `head[obj] == INITIAL + k` where `k` is the *actual* number of `commit_one`s.
But the final step `k == write_count(obj, log)` requires a correspondence between
the runtime's commit count and the abstract log's per-object write count — and
**that correspondence has no carrier in the code** (no log is materialized).
Supplying it would require either (a) the runtime to emit a `Seq<Transaction>`
and a verified correspondence proof (large new design, out of scope tonight), or
(b) an assumption. Per ground rule 1, (b) may **not** be a new
`assume`/`external_body`/`assume_specification`. The only honest form is to state
the correspondence as an **explicit `requires` premise** on a bridging lemma —
which adds zero trust and keeps the dependency visible.

This is the precise, honest boundary of what is mechanizable tonight.

## Plan of record (corrections applied)

- **Deliverable 1 (floor):** Phase 0 (`write_count` + version-is-count lemma),
  Phase 1-hygiene (give L1 a real caller via a connective batch⇒advance_head
  lemma), and the single honest bridging lemma (explicit `requires` premise = the
  runtime↔log correspondence; fully proven body; NO assume/external_body).
- **Correction A attempt:** counted `ObjVersionPred` (`auth@.value == INITIAL + k`)
  to make `head[obj] == INITIAL + k` a theorem. Blocked at `k == write_count`
  per the audit above; will land the counted invariant if green and record the
  residual premise precisely.
- **Phase 3 top theorem (corrections B, C):** only if the harvest fully lands.
  B: theorem stated over per-object VERSIONS (store.apply is external_body, values
  out of scope). C: reader-task completion handled honestly (version determinism
  needs only the writer set; weaken the completed-tasks hypothesis accordingly, or
  provide a reader completion witness).

## Progress log

### Deliverable 1 — COMPLETE (floor; strictly improves baseline)

Three commits, each green:

1. **Phase 0** (`e7d5f75`) — `framework/sequential_model.rs`:

   - `write_count(log, obj) -> nat` (transactions writing obj).
   - `lemma_write_count_drop_last` (monotone under prefix).
   - `lemma_seq_exec_version_is_write_count`: `sequential_execution(log).get_version(obj).value == INITIAL_VERSION + write_count(log, obj)` under no-overflow. Reuses
     `lemma_sequential_step_get_version`. Verus 79.

1. **Phase 1-hygiene** (`a84f7b4`) — `framework/concurrent_refinement.rs`:

   - `lemma_commit_batch_refines_advance_head(before, after)`: requires =
     `commit_effects_concurrent_ghost`'s postcondition; ensures
     `after.versions() == advance_head(before.versions(), before.objs())`.
   - Body **calls L1** (`lemma_advance_write_permits_refines_head`) — L1 was dead
     code (zero callers). Now exercised. Verus 80.

1. **Bridging lemma** (this commit) — `framework/refinement.rs`:

   - `head_matches_write_counts(final_dep, log)` — the explicit runtime↔log
     premise (per-object harvested version == INITIAL + write_count). **Stated as
     a `requires` premise, NOT an assume/external_body — adds zero trust.**
   - `lemma_runtime_version_refines_sequential` — version determinism (correction
     B: versions only). Needs only the version premise, **not** completed_tasks
     (correction C: independent of reader completion). Conclusion: per-object
     `abstraction(final_dep).get_version(obj) == sequential_execution(log).get_version(obj)`.
   - `lemma_runtime_refines_sequential` — full `ExecutionState` equality, adding
     the reader-inclusive `completed_tasks == log_task_ids(log)` premise
     (correction C carrier) and chaining `theorem_deterministic_execution`.
   - Verus 82, 0 errors. TCB unchanged.

**What Deliverable 1 buys over baseline:** L1 is no longer dead code; the
sequential side `version == INITIAL + write_count` is mechanized; and the
runtime⇒sequential chain is now expressed as a *fully-proven* lemma whose only
undischarged input is one explicit premise (`head_matches_write_counts`),
instead of `theorem_deterministic_execution`'s two free-floating hypotheses.
Corrections B and C are baked into the statements.

### Correction A — verified harvest kernel (landed) + counter-field analysis

**Counter-field re-analysis (why the plan's `ObjVersionInner.commits` field is
redundant).** The plan proposes adding a ghost `k` with invariant
`auth@.value == INITIAL + k`. But `auth@.value` *is* the committed version, and
each `commit_one` does exactly `+1` from `INITIAL`, so `k` is *definitionally*
`auth@.value - INITIAL`. A separate field mirrors an existing quantity and adds
no provable content. The real missing piece is not a counter but the **harvest**:
getting the authoritative version out of the `AtomicInvariant` into a durable
`DepState`. So I did **not** add the field; I built the harvest instead.

**Verified harvest kernel (landed, `5426dbc`)** —
`framework/concurrent_boundary.rs:87 lemma_permits_agree_on_authority`:
`opens_invariants any`; one open of the `ObjInvariant` + two `GhostVarAuth::agree`
prove any two write permits for the same authority carry the **same** version.
The conclusion constrains the persistent permit params, so it survives the
invariant close. This is the plan's "single `agree` per object against the
invariant opened as in commit_one" — **verified, no `external_body` drain, no new
trust.** It certifies the terminal permit's version is THE authoritative version.

Why the agree-result can't simply export `head == auth` directly: the authority
lives *inside* the `AtomicInvariant` and the credit to open is `exec`-only
(`vstd/invariant.rs:271`), so the in-invariant value is only observable
transiently; the durable witness is the held `WritePermit` (a `GhostVar`). The
kernel's two-permit agreement is the strongest fact that *escapes* the open.

### Top theorem (landed, `2e39e95`)

`framework/refinement.rs:534 theorem_runtime_refines_sequential` — harvests a
`DepState` from the dispatcher-held terminal permits
(`harvested_dep_state`, :497) and chains `lemma_runtime_refines_sequential`
(:458) ⇒ `theorem_deterministic_execution`. Green at 84 verified.

## FINAL SUMMARY

### What is mechanized (verified in Verus, 84 verified / 0 errors, 25 tests pass)

| Fact | Location |
|---|---|
| `sequential_execution(log).get_version(obj).value == INITIAL + write_count(log,obj)` | `sequential_model.rs:326 lemma_seq_exec_version_is_write_count` |
| One task's commit batch = one `advance_head` step (L1 now **used**) | `concurrent_refinement.rs:75 lemma_commit_batch_refines_advance_head` → calls L1 |
| Verified harvest: terminal permit's version is THE authoritative version (single `agree`) | `concurrent_boundary.rs:87 lemma_permits_agree_on_authority` |
| Version determinism: per-object harvested version == sequential version (needs only the version premise, not reader completion) | `refinement.rs:428 lemma_runtime_version_refines_sequential` |
| Full `ExecutionState` equality from the runtime↔log premise + completion | `refinement.rs:458 lemma_runtime_refines_sequential` |
| **Top theorem:** harvested runtime state refines `sequential_execution(log)` | `refinement.rs:534 theorem_runtime_refines_sequential` |

### What the top theorem proves (precise)

`theorem_runtime_refines_sequential(terminal_permits, completed_tasks, log)`:

```
abstraction(harvested_dep_state(terminal_permits, completed_tasks))
    == sequential_execution(log)
```

i.e. the `DepState` harvested by reading each object's committed version from the
dispatcher-held terminal `WritePermit` equals, **per object version and per
executed-task**, the result of executing `log` sequentially.

**Remaining premises (all explicit `requires`; NONE added to the TCB):**

1. `log_well_formed(log)` — unique task ids.
1. `completed_tasks == log_task_ids(log)` — reader-inclusive completion
   (correction C carrier; the *version-only* lemma at :428 does not need it).
1. `sequential_execution(log).well_formed()` and
   `abstraction(harvested_dep_state(..)).well_formed()` — version floors.
1. `INITIAL + write_count(log,obj) <= MAX_VERSION` — no `u64` overflow.
1. **`terminal_permits[obj].version().value == INITIAL + write_count(log,obj)`** —
   THE single residual sequential fact: the **runtime↔log correspondence**.
1. `write_count(log,obj) > 0 ==> terminal_permits.contains_key(obj)` — coverage
   (dispatcher retains one terminal permit per written object).

### What is trusted / assumed (unchanged from baseline)

- **TCB unchanged.** `external_body`/`assume_specification`/`external`/`assume`
  counts are byte-identical between baseline `f2e3985` and HEAD
  (`external_body` 37 lines, `assume_specification` 3, `external` 2, no new
  `assume(`/`admit(`). I introduced **zero** new trust markers. The string
  "external_body" appears in my diff only inside doc comments and the one
  `opens_invariants any` mask (a verified open, not trust).
- Pre-existing trust (in `docs/verus-tcb.md`): `store.apply` (values out of
  scope — correction B), `wait_and_take`/`publish_permit` mid-chain handoff,
  `TrustedNotify`, `TrustedPool`, `TrustedVdc`/`registered_view`,
  `pre_publish_initial_cells`.

### The honest boundary — what is NOT mechanized and WHY (the blocker)

Premise (5), `terminal_permit.version() == INITIAL + write_count(log,obj)`, is the
**runtime↔log correspondence** and is **not** mechanizable with the current
runtime — it is a *premise*, not a theorem. Reason (decisive audit):

- The runtime materializes **no `Seq<Transaction>` log**. `Transaction`,
  `write_count`, `chain_length` appear nowhere in `verified_rt/`. The "log" is a
  pure spec artifact in `framework/`.
- The VDC tracks per-object registration counts (`registered_view`, advanced
  `+1` per registration) but `registered_view` is `uninterp spec` (trusted) and
  is never tied to a `Seq<Transaction>`.
- Fundamentally, "the runtime was driven by exactly the transactions in `log`" is
  an **input assumption about the caller's intent**, not a runtime invariant: the
  spawn/register exec API takes per-task `obj_versions`, with no `Transaction`/
  `log` type threaded through it. The runtime cannot constrain which tasks the
  caller submits, so the correspondence can never become a theorem at the current
  API boundary.

**The verified harvest discharges the *concurrent* half** of what used to be one
opaque premise: `head[obj] == terminal_permit.version()` (the live authoritative
value, certified by `lemma_permits_agree_on_authority`). **What remains is purely
the *sequential* half**: `terminal_permit.version() == INITIAL + write_count`.
This is exactly the plan's "single residual, purely sequential" item — now
isolated and explicit, and (per ground rule 1) stated as a `requires` premise
rather than a new `assume`/`external_body`.

### To fully close premise (5) in future work (out of scope tonight)

Thread a `Transaction`/`log` through the verified-runtime exec API
(`spawn_task_verified_concurrent` / VDC registration), and prove each task's
registration corresponds to `log[i]` — i.e. give the runtime a *materialized log*
and a verified `registration-count == write_count` lemma. This is the "large new
design" flagged in the audit; it is the only path to making premise (5) a
theorem without new trust. The counter-field/retained-terminal-cap machinery of
the plan does not avoid this: it still bottoms out on the same missing
runtime↔log carrier.

### Files changed (vs baseline `f2e3985`)

- `framework/sequential_model.rs` — `write_count` (:298), `lemma_write_count_drop_last`
  (:313), `lemma_seq_exec_version_is_write_count` (:326).
- `framework/concurrent_refinement.rs` — `lemma_commit_batch_refines_advance_head`
  (:75), which calls the previously-dead L1.
- `framework/concurrent_boundary.rs` — `OpenInvariantCredit` import (:9);
  `lemma_permits_agree_on_authority` (:87).
- `framework/refinement.rs` — `WritePermit` import (:10);
  `head_matches_write_counts` (:407), `lemma_runtime_version_refines_sequential`
  (:428), `lemma_runtime_refines_sequential` (:458), `harvested_head` (:489),
  `harvested_dep_state` (:497), `theorem_runtime_refines_sequential` (:534).
- `NOTES.md` (this file). No runtime/exec code changed; no spec or invariant
  weakened.

### Ledger (plan's "Honesty ledger", updated to actual state)

| Claim | Status now |
|---|---|
| Per-object monotone increment under `AtomicInvariant` (`commit_one`) | mechanized (pre-existing) |
| One-shot handoff serializes per-object commits (`AuthorityProtocol`) | mechanized SM (pre-existing); exec use trusted `external_body` (pre-existing) |
| One task's batch = one `advance_head` (L1) | mechanized **and now used** (`concurrent_refinement.rs:75`) |
| `valid_execution_trace ⇒ per_object_version_correct` (L2) | mechanized (pre-existing) |
| `version == INITIAL + write_count` (sequential side) | **mechanized** (`sequential_model.rs:326`) |
| Verified harvest of authoritative version (single `agree`, no drain) | **mechanized** (`concurrent_boundary.rs:87`) — discharges `head == permit.version` |
| `runtime ⇒ sequential_execution(log)` top theorem | **mechanized as a lemma** (`refinement.rs:534`), with premise (5) explicit |
| `commit_count == write_count` (runtime↔log) | **premise, not theorem** — no carrier (runtime emits no log); ground rule 1 forbids an `assume` |
| Object *values* (not versions) | out of scope (`store.apply` `external_body`; correction B) |
