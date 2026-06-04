# Progress: AuthorityCell wiring Option B (`docs/authority-cell-wiring-option-b.md`)

**Session:** 2026-06-04. **Branch:** `version-refinement-mechanization`. **Not pushed.**
**Baseline at start:** `scripts/verus-check.sh` → 84 verified, 0 errors; `cargo test` → 25 passed.

## Phase 0 — de-risk the shared premise (VDC count fact) — **VERDICT: PROCEED**

**Audit target:** the surviving premise of `theorem_runtime_refines_sequential`
(`verified_rt/state.rs:97-101`):

```
forall|obj| terminal_permits[obj].contains_key
   ==> terminal_permits[obj].version().value == INITIAL_VERSION + write_count(log, obj)
```

The doc calls the runtime side `chain_length(obj)` (= terminal permit version −
INITIAL = number of real `commit_one`s on `obj` = `registered_view[obj] − INITIAL`).

**Finding (audit of `verified_rt/vdc/vdc_model.rs`):** there is **no** `chain_length`
symbol, no per-object commit accumulator, and **no `Seq<Transaction>` log** anywhere
in the runtime. `vdc_model.rs` has only:

- the per-registration version-bump model (`registered_version_from_view`,
  `registered_view_after_verified_rt_registration`), which bumps `registered[obj]`
  by `next_spec()` once per registration touching `obj`;
- per-task write-set / first-occurrence views and the prior/next slot algebra.

So `registered_view[obj].value − INITIAL` provably equals *the number of
registrations touching `obj`*, but `write_count(log, obj)` refers to the theorem's
**free** `log: Seq<Transaction>` parameter, which the runtime never materializes.

**Conclusion.** The count fact cannot be a *proven* runtime lemma — it is the
runtime↔log correspondence and has no carrier. But it is **already, correctly**
modeled as an **explicit premise** of `theorem_runtime_refines_sequential`
(documented there as "a premise, not an `assume`/`external_body`"), structurally
**identical to the already-accepted sibling premise `completed_tasks == log_task_ids(log)`**. It is sound (a conditional refinement premise), satisfiable
with non-empty data, and requires **no forbidden move** and **no new bridge** to
remain as-is.

What Option B changes is *not* this premise's status but the **value fed into it**:
today `terminal_permits` can only be the empty map (the version is fabricated by
`assume_new`, see §Refinement of the plan), so the only sound instantiation is
`write_count ≡ 0`. After Option B the terminal version is the **real** last-published
version, provably equal to the cell's registered slot version, so the premise
becomes a genuine correspondence over non-empty data.

→ **Proceed to Phases 1–5.** The premise already in `state.rs` *is* the single
labeled correspondence; we introduce no new `assume`/`external_body` for it.

## Known risk flagged up front (Phase 4 harvest / blocker B3)

Re-deriving from the runtime (confirming `head-binding-retrofit-progress.md` B1–B3):
the **terminal** cell's `take_cap` for each object is created inside
`register_handles_primitive` (external_body, the DashMap boundary) and is **never**
claimed by any task (no task has the terminal slot as a *prior*). No verified code
ever receives it. Extracting it at quiescence to run `do_take` requires DashMap
access = trusted. GhostOneShot resolves the *cross-thread* carry of the `phase`
token (B2), but **not** the verified extraction of the terminal `take_cap` (B3).

Implication: Phases 1–3 + Phase 4 (publisher routing + genesis publish) are
achievable and deliver the headline soundness win — **real SM end-to-end, real
publish/take chain from genesis, `assume_new` deleted, only `GhostOneShot::{send, wait}` trusted on the handoff path**. The terminal-permit **harvest** (populating
`terminal_permits` to *exercise* the theorem on non-empty data) is gated on the B3
cap-extraction trust question and may require either an extended/ new trusted
DashMap contract (forbidden by this run's gate) or the heavier GSM rewrite. If it
cannot close without a forbidden move, prior phases are left committed-and-green and
this doc records the unmet obligation (stuck protocol).
