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

### Next: correction A (counted ObjVersionPred)

Attempt to discharge the `head == INITIAL + commit_count` half of the premise as
a theorem (strengthen `ObjVersionPred` with a ghost commit count). Residual
`commit_count == write_count` stays a premise (no log carrier — see audit).
