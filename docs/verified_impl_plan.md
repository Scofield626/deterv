# Verified Implementation Plan

## Naming and Scope

This repository should use the following implementation naming consistently:

- `verified_rt/` = **verified implementation**
- `unverified_rt/` = **unverified implementation**

This is not just wording. It is the intended claim boundary for the project.

The main machine-checked claim is:

- the deterministic-execution framework is verified
- `verified_rt/` is the verified implementation of that framework, modulo a small
  standard-library substrate TCB

The async Tokio path in `unverified_rt/` is still useful, but it should be described
as:

- an unverified implementation
- a legacy or engineering implementation
- outside the machine-checked implementation claim

## Proper TCB Scope

### Fully verified kernel

These should remain part of the fully verified story:

- `framework/`
- `framework/refinement.rs`
- `sync/pessimistic/protocol.rs`
- `verified_rt/lifecycle.rs`
- `verified_rt/signal_facts.rs`
- `verified_rt/signal.rs` except for the `spin_loop` assumption

### Trusted but acceptable substrate

These are reasonable to leave in the trusted boundary:

- `std::thread` and `std::sync::mpsc` via `verified_rt/pool.rs`
- `std::sync::RwLock` and `HashMap` via the exec shell in `verified_rt/vdc/vdc_exec.rs`
- `std::hint::spin_loop`
- `invoke_task_body` in `verified_rt/task.rs`

Reason:

- this is standard platform/library substrate trust
- other Verus projects make analogous choices for OS calls, hardware models,
  client libraries, or crypto backends
- verifying these internals would be expensive and would not materially improve
  the determinism argument

### Remaining trusted semantic item outside the verified implementation

For the async path only, `await_deps_proof` in
`sync/pessimistic/runtime.rs` may remain trusted, because it stands for Tokio
await behavior. That trust should be attached to the unverified implementation,
not to the verified one.

## Tracking Plan

- [x] Update top-level docs and comments so `verified_rt/` is always described as
  the verified implementation and `unverified_rt/` as the unverified implementation.

- [x] Verify `init_controller` in `sync/pessimistic/dep_controller.rs`.
  This should be a direct ghost construction from `dep_state.head`.

- [x] Verify `register_task` in `sync/pessimistic/dep_controller.rs`.
  This should be a verified ghost map update rather than a trusted semantic
  assumption.

- [x] Explicitly mark `unverified_rt/` as out-of-scope for the machine-checked
  implementation claim.
  `unverified_rt/correspondence.rs` should remain documentation for the unverified
  implementation, not be read as proof of a verified one.

- [ ] Keep the `verified_rt/` substrate trusted, but avoid adding new semantic
  trust there.
  New `external_body` items in `verified_rt/` should be limited to platform
  substrate, not proof-significant dependency semantics.

- [x] Remove dead proof plumbing from `verified_rt/vdc.rs`.
  Current known targets include the dead slot/batch linking specs and helper
  lemmas, the unused non-stateful `next_task_id`, and stale comments.

- [x] Collapse the registration witness stack in `verified_rt/vdc.rs`.
  The target shape is one canonical internal registration result instead of
  layered `VerifiedRtRegistration`, `VerifiedRtRegistrationWitness`, and extra batch
  wrappers where they are not needed.

- [x] Simplify `verified_rt/lifecycle.rs` to consume the minimal witness data.
  In particular, remove proof-side signal batch indirection if direct
  `signal_obligations` use is sufficient.

- [x] Split `verified_rt/vdc.rs` by role.
  Target modules: `vdc_exec.rs`, `vdc_model.rs`, `vdc_linking.rs`.

- [x] Add `#![deny(unsafe_code)]` to non-adapter code paths where practical.
  This now covers `framework/`, `sync/`, and the proof-heavy `verified_rt`
  modules, while excluding `verified_rt/pool.rs` and `verified_rt/signal.rs`
  because Verus `assume_specification` is linted as unsafe.

## Recently Completed

- Repository docs now consistently describe `verified_rt/` as the verified
  implementation and `unverified_rt/` as the unverified implementation.
- `unverified_rt/correspondence.rs` now explicitly documents the unverified Tokio
  path as outside the machine-checked implementation claim.
- `init_controller` and `register_task` are now verified ghost code rather
  than trusted semantic adapters.
- `verified_rt/vdc.rs` is now a thin module root over
  `verified_rt/vdc/vdc_exec.rs`, `verified_rt/vdc/vdc_model.rs`, and
  `verified_rt/vdc/vdc_linking.rs`, so the trusted shell and proof-side model
  are physically separated.
- `verified_rt/lifecycle.rs` now consumes the registration witness's
  `wait_witnesses` map directly and no longer routes signal reasoning through a
  separate batch wrapper.
- `#![deny(unsafe_code)]` is now enforced in `framework/`, `sync/`, and the
  proof-heavy `verified_rt` modules.
- `verified_rt::TaskSpec` now provides the normalized task-input boundary, so
  `unique_obj_ids` and the `u64::MAX` sequence-number guard are discharged once
  at construction time instead of on every `spawn_task_verified` caller.

## Priority Order

1. Keep `verified_rt/` trust limited to platform substrate rather than protocol semantics.
1. Keep proof-side witness layering from growing again unless it buys clear solver wins.
1. Keep `TaskSpec` as the only task-input normalization boundary for the verified implementation.

## Success Criteria

The plan is successful if:

- the project docs make one unambiguous verified-implementation claim
- semantic trust in `sync/pessimistic/dep_controller.rs` is removed
- the remaining `verified_rt/` TCB is clearly standard-library substrate only
- `verified_rt/` becomes materially smaller and easier to read without weakening
  the lifecycle proof
