# verified_rt Proof-to-Code Ratio Plan

Date: 2026-03-12

## Goal

Reduce proof LOC in `verified_rt/` without weakening the verification claim.

This plan now has two phases:

- Phase 1: low-risk local cleanup
- Phase 2: remove structural proof waste that no longer serves the runtime

The objective is not a lower raw lemma count by itself. The objective is a
smaller proof surface with the same refinement story.

## Phase 1: Completed

### 1. Harness cleanup in `lifecycle.rs`

Add a small helper lemma for the single-object harness setup. The helper should
establish, for `Seq::empty().push((obj, ver))`:

- `obj_versions_match_registered`
- `initial_obj_versions_resolved`
- `obj_versions_at_or_above_initial`
- `signal_fact_ctx_covers_non_initial_obj_versions`

This replaces the repeated assertion blocks in
`harness_verified_rt_two_task_chain`.

Reason:

- low risk
- reduces repetition without changing proof structure

### 2. Trim local proof noise in `TaskSpec::validate_obj_versions`

Try removing proof-only identity chains in the inner duplicate-detection loop
when they merely restate the loop guard or branch condition.

Target:

- simplify the duplicate-hit branch
- remove the negative-case proof block if Verus can infer the inequality from
  the negated `if`

Reason:

- localized
- easy to rollback if the solver needs the assertions

### 3. Trim local proof noise in `compute_slots`

Simplify the proof block in the `compute_slots` loop by removing the trivial
`ignore_prior` / `ignore_next` branches where the loop invariant already
captures the empty-case state.

Also try trimming the corresponding post-loop ignore branches if they are
redundant.

Reason:

- purely local cleanup
- no effect on proof architecture

### 4. Add one overflow helper in `vdc_linking.rs`

Introduce a small helper lemma for the common case:

- given a write set
- and a proof that every explicitly registered written object is below
  `u64::MAX`

derive:

- `registered_version(ctrl, obj).value < u64::MAX` for every written object

Use it to remove repeated `ctrl.registered.contains_key(obj)` / default-to-
`INITIAL_VERSION` case splits in the linking and lifecycle layers.

Reason:

- real proof compression
- preserves the current witness/lifecycle layering

### 5. Trim chaining in `lemma_next_slot_seq_indexes`

Try removing intermediate identity assertions that only spell out sequence
append and length equalities before the final quantified assertion.

Reason:

- local cleanup
- low risk

The completed first pass already landed:

- helper-driven harness cleanup in `lifecycle.rs`
- local proof trimming in `TaskSpec::validate_obj_versions`
- local proof trimming in `compute_slots`
- one shared overflow helper in `vdc_linking.rs`
- trimming of `lemma_next_slot_seq_indexes`

## Phase 2: Structural Reduction

The next pass is more aggressive, but still scoped to proof-layer structure.

This phase has now landed:

- the dead `compute_slots` subtree is removed
- registration and lifecycle now reason directly over `Permit`
- the extra commit-proof bridge lemma is gone

### 1. Delete the dead `compute_slots` subtree

After the fused `register_handles_primitive` path landed, the old
`compute_slots` helper in `verified_rt/vdc/vdc_exec.rs` is no longer called.
That makes the following subtree dead:

- `compute_slots`
- `prior_slots_match_obj_versions`
- `next_slots_match_obj_versions`
- `lemma_prior_slot_seq_push`
- `lemma_next_slot_seq_push`
- `lemma_next_slot_seq_indexes`
- `lemma_prior_slot_seq_matches_obj_versions`

`prior_slot_seq` and `next_slot_seq` stay. They are still part of the live
registration-handle contract.

Why this is safe:

- the fused registration path does not call `compute_slots`
- the proof subtree above only exists to prove postconditions for that dead
  helper
- removing it does not change the runtime or the proof obligations of the live
  handle-registration path

### 2. Remove `WaitWitness` / `SignalObligation`

The current witness layer in `verified_rt/vdc/vdc_linking.rs` repackages
`Permit` fields into:

- `WaitWitness { obj, ver }`
- `SignalObligation { obj, next_ver }`

Those wrappers add:

- extra ghost maps on the registration result
- match predicates relating the maps back to `Permit`
- one extra bridge theorem for commit-proof alignment
- extra construction code in registration and extra destructuring in lifecycle

This pass removes that indirection and makes the lifecycle reason directly over
`permit.deps` and `permit.writes`.

Why this is acceptable now:

- the wrappers do not encode extra semantics
- the current direct `Permit` story remains local to `verified_rt`
- the signal-fact protocol is still the same intermediate proof layer; only the
  packaging changes

### 3. Fold the commit-proof bridge into the direct `Permit` story

Once `SignalObligation` is gone, the old
`lemma_commit_proof_matches_signal_obligations` no longer carries its own
weight. The lifecycle can rely on `commit_and_prove` directly and avoid the
extra bridge theorem.

### 4. Keep skipped items skipped

These are still intentionally out of scope:

- bundling simulation preconditions into one large predicate
- replacing the tokenized signal-fact state machine
- changing framework-level representations just to reduce `verified_rt` LOC

## Validation Gate

After each implementation batch:

1. `./scripts/verus-check.sh`
1. `cargo test --no-run`

The current baseline is:

- `79 verified, 0 errors`

Benchmarks are still out of scope for this proof-ratio pass.
