# Progress: AuthorityCell wiring Option B (`docs/archive/authority-cell-wiring-option-b.md`)

> The [archive index](README.md) maps the former controller files to current modules.
> Historical record: the design and verification status below describe an earlier implementation.
> See [the runtime contract](../../framework/spec/runtime.rs) for the result that supersedes `theorem_runtime_re_count`.
> The [trust inventory](../verus-tcb.md) and [task contract](../task-semantics.md) list the assumptions about shared storage.

**Session:** 2026-06-04. **Branch:** `version-refinement-mechanization` (since merged into `verus`, the canonical branch).
**Baseline at start:** `scripts/verus-check.sh` → 84 verified, 0 errors; `cargo test` → 25 passed.

## Phase 0 — de-risk the shared premise (VDC count fact) — **VERDICT: PROCEED**

**Audit target:** the surviving premise of `theorem_runtime_refines_sequential`
(`verified/pes/spec.rs:97-101`):

```
forall|obj| terminal_permits[obj].contains_key
   ==> terminal_permits[obj].version().value == INITIAL_VERSION + write_count(log, obj)
```

The doc calls the runtime side `chain_length(obj)` (= terminal permit version −
INITIAL = number of real `commit_one`s on `obj` = `registered_view[obj] − INITIAL`).

**Finding (audit of `verified/pes/vdc/task_spec.rs`):** there is **no** `chain_length`
symbol, no per-object commit accumulator, and **no `Seq<Transaction>` log** anywhere
in the runtime. `vdc_model.rs` has only:

- the per-registration version-bump model (`registered_version_from_view`,
  `registered_view_after_registration`), which bumps `registered[obj]`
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

## Outcome (2026-06-05)

| Phase | What | Result |
|-------|------|--------|
| 0 | de-risk VDC count fact | ✅ verdict PROCEED (sound premise, no new bridge) |
| 1 | `GhostOneShot<G>` | ✅ landed (`1602eb8`), verus green |
| 2 | `do_publish`/`do_take` + split ctor | ✅ landed (`98d2126`), +3 verified |
| 3+4 | real chain + genesis, delete `assume_new` | ✅ landed (`66af517`), 91 verified |
| 5 | dead-code drop + trust docs + mirror | ✅ landed (`0b20ca9`), 88 verified |
| 4-harvest | populate `terminal_permits`, exercise theorem | ✅ **closed later** via recommendation 1 (see "B3 close-out" below) |

**Final gates:** `scripts/verus-check.sh` → **88 verified, 0 errors** (baseline 84;
peaked at 91 before dead `AuthorityInstance` was removed). `cargo test` → **25
passed**.

### What is now real (the headline soundness win)

- `AuthorityCell::publish_permit` and `wait_and_take` are **verified** (no longer
  `external_body`); `wait_and_take`'s permit `wf`/slot/version/`auth_id` are
  **proven** from `wf_authority_content` via `do_take`. **`assume_new()` is
  deleted** from the cell.
- `pre_publish_initial_cells` is a **real verified genesis publish** (real
  `do_publish` of the genuine initial `WritePermit` + `GhostOneShot::send`); its
  `assume_new()` is deleted. Only the DashMap insert (`store_genesis_cell`)
  stays `external_body`, and it makes no ghost-routing claim.
- The linear `phase` token flows genesis/publisher → `GhostOneShot` → taker for
  the whole inter-task chain; the SM `authority` storage genuinely holds the
  permit between publish and take.
- **Only `GhostOneShot::{send,wait}` is trusted on the handoff path** (the
  one-token cross-thread relay). This is the §Refinement "removes an unsoundness
  and replaces it with a liveness-flavored trusted channel" upgrade.

### Trust-surface delta (`verified/pes`)

- `authority_cell.rs`: **2 → 0** `external_body`. `assume_new`: **2 sites
  deleted** (cell + genesis); the only remaining `Tracked::assume_new()` is
  `GhostOneShot::wait` (`signal.rs`) — the allowed relay.
- `signal.rs`: `+4` `external_body` for `GhostOneShot` (struct + `new`/`send`/
  `wait`); `TrustedNotify` retained but now unused by the verified path.
- `vdc_exec.rs`: `pre_publish_initial_cells` `external_body → verified`; new
  `store_genesis_cell` (`external_body`, pure DashMap storage, no ghost claim).
  `register_handles_primitive` (already `external_body`) extended to also route
  the `phase` token in its existing bundle — same registration-trust shape, no
  new `external_body`.

### Phase 4 harvest — why it is blocked (B3, confirmed)

Goal: populate `ConcurrentRtState::terminal_permits` from a real run so
`theorem_runtime_refines_sequential` (`state.rs:84`) is exercised on non-empty
data instead of only the empty (`write_count ≡ 0`) instantiation.

For each written object the **terminal** cell's `take_cap` is created inside
`register_handles_primitive` (the trusted DashMap boundary) and is **never
claimed** by any task — no task has the terminal slot as a *prior*. Verified code
only ever receives *prior* take caps (`prior_take_caps`); the terminal one stays
in the DashMap. `PoolHandle::join` returns only `T`, and there is no verified
post-`join` dispatcher site.

To run `do_take` on a terminal cell at quiescence, verified code must obtain
`(Arc<terminal_cell>, Tracked<take_cap>)` out of the DashMap. The only mechanism
is a **new `external_body` extraction primitive** surfacing a tracked `take_cap`
with a trusted instance-linking claim — i.e. **new trusted surface on the handoff
path**, which this run's gate forbids ("the ONLY `external_body` left on the
handoff path may be `GhostOneShot::{send,wait}`"). The forbidden alternatives
(`assume`/fabricate a terminal `WritePermit`; read the corrupted `auth`; the
commit-count `k`) are all ruled out by the plan's §Refinement and the run's
SOUNDNESS TRAPS. GhostOneShot resolves the cross-thread *phase* carry (B2) but
**not** the verified extraction of the terminal *take_cap* (B3).

**The harvest was therefore not implemented.** No `terminal_permits` are
populated; `theorem_runtime_refines_sequential` remains sound but exercised only
on the empty head — unchanged from before this run on that one axis.

### Recommendation for closing the harvest (two honest options)

1. **Accept a register-shape extraction primitive (smallest diff).** Add one
   `external_body` `take_terminal_cell(obj, ver) -> (Arc<cell>, Tracked<take_cap>)`
   whose trusted claim (`take_cap.instance_id() == cell.inst_id()`) is the **same
   kind** the existing `register_handles_primitive` already makes for
   `prior_take_caps` — it surfaces a *real* linear token and fabricates nothing;
   the subsequent `wait_and_take`/`do_take` and the `terminal_permits` `wf` are
   fully verified. This is sound (no content fabrication) but is a conscious
   relaxation of "only `GhostOneShot` `external_body` on the handoff path", so it
   needs explicit sign-off. With it, the theorem is exercised on real versions
   (`terminal_permits[obj].version() == registered_view[obj]`), leaving only the
   Phase-0 runtime↔log premise (which no mechanism discharges).
1. **GSM rewrite (`docs/archive/tokenized-gsm-plan.md`).** Make the version map a
   `tokenized_state_machine!` whose held token *is* the value; the terminal
   withdraw becomes genuinely verified (no extraction primitive). Heavier, but
   the only route to a non-trusted terminal harvest.

Either way `ConcurrentRtState::head()` is unchanged, so Phases 1–5 are not wasted.

## B3 close-out (2026-08-09): recommendation 1 accepted and landed

Recommendation 1 (register-shape extraction primitive) was signed off and
implemented:

- `TrustedVdc::take_terminal_cell_primitive` (`vdc_exec.rs`,
  `external_body`) surfaces the terminal cell + its stored, never-claimed
  `take_cap`. Its trusted claims (slot identity, auth-id routing, cap↔cell
  instance linking) are the same class `register_handles_primitive` already
  makes for `prior_take_caps`; it surfaces a real stored linear token and
  fabricates nothing. Verified wrapper: `take_terminal_cell`.
- `harvest_terminal_permit` (`task.rs`, **verified**) runs the verified
  `wait_and_take` on the terminal cell and moves the proven permit into
  `ConcurrentRtState::terminal_permits`, preserving `wf`.
- `tests/verified/refinement.rs` (`run_refinement_e2e`, **verified driver**,
  wired into the smoke suite) runs the concrete log `T1:w{x}, T2:w{x,y}, T3:w{y}` through the real runtime, harvests `x@4, y@4`, and instantiates
  `theorem_runtime_refines_sequential` on the non-empty harvested state —
  every spawn precondition, the registered-view evolution, and all theorem
  premises (including the runtime↔log correspondence, discharged concretely
  for this literal log) are checked by Verus.

The Phase-0 runtime↔log premise is unchanged in general: for arbitrary
workloads it remains an explicit `requires`. What is new is that the theorem
is no longer instantiable only on the empty map — the e2e driver discharges
the premise for a real, non-trivial run.
