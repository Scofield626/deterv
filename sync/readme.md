# Concrete Implementations (`sync/`)

Two alternative ghost-state management strategies, all built on the
reusable framework (`ghost_state.rs`, `boundary.rs`, `refinement.rs`).

## `tokenized/`

VerusSync `tokenized_state_machine` for token-based ghost management.

- **`sync_sm.rs`** — `CommitSM` state machine (`head` + `completed_tasks`)
  with a single `commit` transition using `advance_head`
- **`sync_api.rs`** — `TokenizedCommitCtx` wrapper struct with token
  coherence invariant

## `pessimistic/`

Full pessimistic scheduling lifecycle: register deps, await, execute,
commit, notify successors. Corresponds step-for-step to `spawn_task`.

- **`dep_controller.rs`** — ghost model of `VersionedDependencyController`;
  `register_task` derives the `Permit` from the controller state
- **`runtime.rs`** — trusted `TrustedNotifyAdapter` (await/notify)
- **`protocol.rs`** — `CommitProof` linear token + `commit_and_prove`
- **`lifecycle.rs`** — `lifecycle_with_controller` composing the full flow
- **`harness.rs`** — end-to-end proofs:
  1. Single task on one object
  1. Independent writes on two objects
  1. Three-task chain on one object
  1. Controller registration + `CommitProof` flow
