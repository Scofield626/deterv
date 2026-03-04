# Concrete Implementations (`sync/`)

Three alternative ghost-state management strategies, all built on the
reusable framework (`ghost_state.rs`, `boundary.rs`, `refinement.rs`).

## `tracked/`

Plain `tracked` ghost structs — the simplest approach. Validates the
framework by calling `commit_effects` directly in a harness proof.

- **`ghost_impl.rs`** — single-task commit harness

## `tokenized/`

VerusSync `tokenized_state_machine` for token-based ghost management.

- **`sync_sm.rs`** — `CommitSM` state machine (`head` + `completed_tasks`)
  with a single `commit` transition using `advance_head`
- **`sync_api.rs`** — `TokenizedCommitCtx` wrapper struct with token
  coherence invariant

## `pessimistic/`

Full pessimistic scheduling lifecycle: mint permit, await deps, execute,
commit, notify successors.

- **`permit_mint.rs`** — trusted `mint_permit` (`#[verifier::external_body]`)
- **`runtime.rs`** — trusted `TrustedNotifyAdapter` (await/notify)
- **`lifecycle.rs`** — `pessimistic_lifecycle` proof composing the full flow
- **`harness.rs`** — end-to-end proofs:
  1. Single task on one object
  1. Two tasks, same object (sequential chain)
  1. Two tasks, independent objects
  1. Three-task chain (full inductive argument)
