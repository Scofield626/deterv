┌─────┬───────────────────────────────────────────────────────────────────────────────────────────────────────────┬──────────────┐
│ # │ Issue │ Source │
├─────┼────────────────────────────────────────────────────────────────────────────────────────────────────────────┼─────────────┤
│ 1 │ Solver-selected triggers in quantified proofs. Auto-trigger notes at task.rs:922,981,1136, state.rs:40, │ yours P1 │
│ │ refinement.rs:151, sequential_model.rs:68. Small edits destabilize these. │ │
├─────┼────────────────────────────────────────────────────────────────────────────────────────────────────────────┼─────────────┤
│ 2 │ Mega proofs coupled through positional foralls. task.rs:448 (materialize permits), :601 (publish │ yours P2 + │
│ │ successor), :695 (register), :841 (run_registered). Re-proven alignment facts across all four. │ mine P1#6–8 │
├─────┼────────────────────────────────────────────────────────────────────────────────────────────────────────────┼─────────────┤
│ 3 │ VDC registration transition is a long local script. vdc_exec.rs:390,550,636,923: remove-then-insert over │ yours P3 + │
│ │ pending_take_caps × registered × slot sets. │ mine P1#6 │
├─────┼────────────────────────────────────────────────────────────────────────────────────────────────────────────┼─────────────┤
│ 4 │ Trusted seams on central paths. task.rs:241 (materialize_task_invariant_seq), authority_cell.rs:129,148, │ yours P4 + │
│ │ pool.rs:51, vdc_exec.rs:873 (register_handles_primitive too coarse). │ mine P0#1,4 │
├─────┼────────────────────────────────────────────────────────────────────────────────────────────────────────────┼─────────────┤
│ 5 │ AuthorityCell has no verified Pending→Ready→Taken state machine. authority_cell.rs:23,129,148. │ yours P5 + │
│ │ Wakeup-to-permit coupling is trusted. │ mine P0#2 │
├─────┼────────────────────────────────────────────────────────────────────────────────────────────────────────────┼─────────────┤
│ 6 │ Unsafe typestate cast ReadWrite → ReadOnly via PhantomData layout assumption (task.rs:41-54). Not │ mine P0#3 │
│ │ Verus-checked. │ (new) │
├─────┼────────────────────────────────────────────────────────────────────────────────────────────────────────────┼─────────────┤
│ 7 │ Inline loop-level semantic invariants that should be named predicates (vdc_model.rs:60, task.rs:622). │ yours P6 │
│ │ Edit-cost hotspot. │ │
├─────┼────────────────────────────────────────────────────────────────────────────────────────────────────────────┼─────────────┤
│ 8 │ Dead / un-wired lemma lemma_adjacent_swap_preserves_execution (refinement.rs:437-493) — no top-level │ mine P1#10 │
│ │ caller discharges its overflow precondition. │ │
├─────┼────────────────────────────────────────────────────────────────────────────────────────────────────────────┼─────────────┤
│ │ Style drift. u64::MAX literals everywhere (no MAX_VERSION); -1i64 as int sentinel in │ │
│ 9 │ last_writer_in_prefix; broadcast use scattered; inconsistent pub(crate) open spec vs uninterp spec; │ mine P2 │
│ │ ghost_state.rs 24 lines; debug seen_ids inside trusted struct. │ │
├─────┼────────────────────────────────────────────────────────────────────────────────────────────────────────────┼─────────────┤
│ 10 │ Test gap. tests/verified_rt_integration.rs exercises mirrors, not tracked-cap artifacts — trusted-shell │ yours P7 │
│ │ regressions can escape the test suite. │ │
├─────┼────────────────────────────────────────────────────────────────────────────────────────────────────────────┼─────────────┤
│ 11 │ Doc / memory drift. docs/optimistic-rt-\* references a non-existent module; memory claims "validated O(n²) │ mine P3 │
│ │ uniqueness" while vdc_model.rs is O(n) via HashSet; untracked .humanize/. │ │
└─────┴────────────────────────────────────────────────────────────────────────────────────────────────────────────┴─────────────┘

______________________________________________________________________

Final plan

Phase 1 — Trigger hardening (low risk, immediate)

Run scripts/verus-check.sh with output captured. For every auto-trigger note, either:

- annotate an explicit #[trigger] on the intended pattern, or
- add #![auto] only when the auto-pick is clearly stable.

Start set: task.rs:922,981,1136, state.rs:40, refinement.rs:151, sequential_model.rs:68. Also audit
pending_take_caps_match_registered (vdc_exec.rs:151-168) — double #[trigger] on different maps is a known landmine. Gate: baseline
passes with zero auto-trigger warnings.

Phase 2 — Named alignment predicates for task.rs

Extract reusable open spec fn predicates so alignment facts aren't re-proved four times:

- cells_align_with_slot_seq(cells, slots)
- caps_align_with_auth_ids(caps, slots, auth_ids)
- permits_align_with_obj_versions(permits, obj_versions, invariants)
- bundle_caps_match_task(bundle, obj_versions, auth_ids) (already implicit — formalize it)

Refactor materialize_task_write_permits_rec (:448), publish_successor_cells (:601), register_task_concurrent (:695), and
run_registered_task_concurrent (:841) to thread these predicates instead of positional forall|i| ....

Phase 3 — VDC registration transition lemmas

Replace the monolithic proof block in register_task_bundle_with_state (vdc_exec.rs:923) with four transition lemmas at the natural
cut points:

- (a) domain evolution: registered.dom() ∪ write_set
- (b) preservation of untouched slots
- (c) uniqueness of generated slots (prior + next)
- (d) auth agreement of newly inserted caps

The supporting fns at :390,550,636 already cover parts of these — consolidate and invoke from the top-level proof.

Phase 4 — TCB seam audit & narrowing

Produce a one-page docs/verus-tcb.md refresh listing every external_body / assume_specification / uninterp spec with: trusted
predicate, justification, downstream callers. Then:

- Split register_handles_primitive (vdc_exec.rs:873) into a verified shell + a narrow external_body around the DashMap::entry call.
- Evaluate whether materialize_task_invariant_seq (task.rs:241) can be replaced by a tracked-map-to-seq lemma using
  tracked_borrow-style patterns, eliminating the panic!-body.
- Evaluate replacing the unsafe ReadWrite → ReadOnly cast (issue #6) with a verified as_read_only(&self) -> &StoreHandle\<S, ReadOnly>
  that borrows.

Seams that cannot be narrowed keep their justification in-code, next to the annotation, not only in docs.

Phase 5 — (Conditional) AuthorityCell state machine

Only if trust reduction remains a project goal after phases 1–4: design a tokenized state machine or invariant-owned payload for
Pending → Ready(WritePermit) → Taken and replace take_waited_permit/publish_permit bodies. Defer: current proof surface is too
brittle to re-architect safely before phases 1–3.

Phase 6 — Loop-predicate hoisting & dead code

- Hoist inline prefix invariants in vdc_model.rs:60 and task.rs:622 into named predicates (issue #7).
- Decide lemma_adjacent_swap_preserves_execution: wire into a top-level theorem_schedule_independence or quarantine it (issue #8).

Phase 7 — Style polish

- Introduce MAX_VERSION / SeqNum::can_advance.
- Replace -1i64 as int with Option<int>.
- Consolidate broadcast use.
- Fold ghost_state.rs into types.rs.
- Move debug seen_ids out of the trusted struct body (cfg-gated wrapper).

Phase 8 — Tests & hygiene

- Add a Verus-ghost-level test (a small verus! module asserting lemma chains compose) to close the gap
  tests/verified_rt_integration.rs leaves (issue #10).
- Refresh docs/ (remove/park optimistic-rt-\*); fix memory's "O(n²) validation" drift; resolve .humanize/ (gitignore or remove).
- Re-baseline "verified / errors / tests passing" counts in project memory.

Standing gate (issue #0 in your plan)

Every patch touching framework/ or verified_rt/:
scripts/verus-check.sh # must pass with zero auto-trigger notes
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
New auto-trigger output is a regression, even if verification still succeeds.

______________________________________________________________________
