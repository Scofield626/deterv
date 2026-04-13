// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0

# Optimistic RT Proof Optimization Plan

This note captures the current proof-bulk review for `optimistic_rt/` and the
execution order for simplifying it without widening the trusted boundary or
changing the proof story.

The goal is not "fewer proof lines" in isolation. The goal is smaller,
single-sourced proofs with fewer reassurance assertions, fewer duplicated case
splits, and cleaner dependence on lemma postconditions.

## Scope

Primary targets:

- `optimistic_rt/task.rs`
- `optimistic_rt/ordering.rs`

Secondary constraint:

- Keep the runtime/trust boundary unchanged. This is a proof simplification
  pass, not a trust-surface expansion.

## Current Findings

### `optimistic_rt/task.rs`

The main proof inflation is in `try_commit_optimistic` and a few small worker
loop reassurance blocks.

High-signal issues:

1. `lemma_pool_remove_matches_prefix` restates its own postcondition in the
   body.
1. `lemma_reinsert_advanced_preserves_prefix` carries three large `assert forall`
   blocks, with repeated invariant/domain reasoning.
1. `try_commit_optimistic` over-proves:
   - object-sequence construction facts
   - base-pool disjointness
   - new-pool facts already ensured by callees
1. Worker/validator loops carry reassurance assertions that should come from
   scheduler contracts or callee postconditions.
1. The entrypoint has a few definitional equalities proved explicitly rather
   than relied on directly.

Expected result:

- Remove redundant reassurance proofs.
- Push reusable object-sequence and domain facts into helper lemmas when that
  is simpler than repeating case analysis inline.
- Trust established lemma postconditions instead of re-proving them at call
  sites.

### `optimistic_rt/ordering.rs`

The file is structurally clean, but the four preservation lemmas repeat the
same three proof patterns:

1. the committed prefix remains committed
1. any committed status must still lie in the prefix
1. any validating status must still be exactly `validation_idx`

Expected result:

- Consolidate repeated proof patterns only if the helpers are genuinely
  smaller than the duplicated blocks.
- Do not force abstraction if it makes the proof less local or harder to audit.

## Execution Order

### Phase 1: Low-risk cleanup in `task.rs`

These are the first changes to make because they mostly remove reassurance
assertions without changing proof architecture.

1. Remove trivial entrypoint proof blocks in `execute_optimistic`.
1. Remove worker-loop bounds assertions where method postconditions already
   establish them.
1. Remove reassurance assertions after `try_commit_optimistic` and
   `advance_one_tx_verified` calls where the postconditions already state the
   result.
1. Tighten local helper signatures only if needed to let Verus accept the
   smaller call sites.

Success condition:

- `task.rs` gets smaller without adding new helper layers.

### Phase 2: Simplify `try_commit_optimistic`

This is the highest-value reduction in proof bulk.

1. Replace the inline `tx_obj_seq` set-equivalence proof with a small helper
   lemma if the direct assertion is not sufficient.
1. Collapse base-pool disjointness to a short argument driven by
   `lemma_pool_remove_matches_prefix`.
1. Remove redundant new-pool checks before
   `lemma_reinsert_advanced_preserves_prefix` if the callee contract is already
   enough.
1. Keep the staged structure of the function intact:
   runtime validate -> remove permits -> ghost advance/reinsert -> runtime
   release.

Success condition:

- `try_commit_optimistic` remains the same protocol proof, but with fewer
  inline proof-only blocks and less duplicated set reasoning.

### Phase 3: Simplify the local helper lemmas in `task.rs`

1. Trim `lemma_pool_remove_matches_prefix` so the body proves only what is not
   already immediate from the signature.
1. Trim `lemma_reinsert_advanced_preserves_prefix`, preferably by collapsing the
   repeated domain/invariant/version reasoning into smaller facts.
1. Add helper lemmas only when they remove real repetition across call sites or
   across multiple quantifier blocks.

Success condition:

- The helper lemmas remain readable and local, with less duplication between
  preconditions, postconditions, and body assertions.

### Phase 4: Consolidate repeated patterns in `ordering.rs`

1. Inspect whether the three repeated preservation patterns can be expressed as
   small local helpers without obscuring the transition-specific argument.
1. Only keep helpers that reduce the total proof surface and keep the
   state-transition argument local.
1. If helper extraction makes the model proof harder to read, keep the current
   local proofs.

Success condition:

- Either `ordering.rs` becomes shorter with small reusable helpers, or it stays
  unchanged with a documented reason that local duplication was clearer.

## Guardrails

- Preserve the current trust surface.
- Do not widen specs or add generic proof frameworks without immediate payoff.
- Prefer direct use of existing postconditions over new helper lemmas.
- Keep proof changes localized and auditable.
- Re-run full gates after each completed phase:
  - `cargo fmt --all`
  - `./scripts/verus-check.sh`
  - `cargo test`
  - `cargo clippy --workspace --all-targets -- -D warnings`

## Acceptance Criteria

The pass is successful if:

1. The optimistic runtime proof remains green.
1. The trusted boundary is unchanged or narrower.
1. `task.rs` loses redundant reassurance blocks.
1. `ordering.rs` only changes when the new proof structure is genuinely
   simpler.
1. The new proof story is easier to audit than the old one.

## Current Status

Completed in this pass:

- Phase 1: low-risk `task.rs` reassurance proofs removed.
- Phase 2: `try_commit_optimistic` proof reduced by extracting object-sequence
  facts and replacing repeated inline set case analysis with small local
  set-algebra lemmas.
- Phase 3: partial helper cleanup in `task.rs`, focused on removing duplicated
  domain reasoning and shrinking the call-site proof burden.
- Phase 4: `ordering.rs` now uses one shared helper for the three
  non-commit transitions (`execute`, `begin_validate`, `mark_reexec`), removing
  repeated committed-prefix / committed-implies-prefix / validating-index proof
  blocks while keeping the `commit` case local.
