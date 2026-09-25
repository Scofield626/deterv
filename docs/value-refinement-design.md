# Value Refinement Design: Coupling the Physical Store to Ghost State

This document specifies a plan to close a verification gap in the
`commit_effects` boundary and to extend the proof from a *version refinement*
to a *value refinement*. For the runtime architecture see
[verified_rt_design.md](verified_rt_design.md); for the trust inventory see
[verus-tcb.md](verus-tcb.md).

## 1. The gap

`commit_effects_concurrent` (`framework/concurrent_boundary.rs`) runs the
physical write and then advances ghost state:

```rust
store.apply(task_id, writes);
commit_effects_concurrent_ghost(Tracked(invariants), permits)
```

**The physical `store.apply` is invisible to the proof.** Commenting it out
leaves verification at `83 verified, 0 errors` — confirmed empirically.

Four structural facts cause this:

1. **`StoreHandle` has no spec view.** It is `external_body`
   (`framework/store.rs`) with no `spec fn view()`. Verus has zero spec-level
   knowledge of store contents.
1. **`apply` has no postcondition.** It is `external_body`, returns `()`, no
   `ensures`. From Verus's view it is a pure side effect on an opaque object.
1. **`commit_effects_concurrent`'s postconditions are version-ghost only.**
   They describe the returned `AccessPermitList`, produced entirely by
   `commit_effects_concurrent_ghost`. None mention store values.
1. **The spec model has no values.** `Transaction { task_id, write_set }`;
   `ExecutionState { object_versions, executed_tasks }`. `sequential_execution`
   evolves *versions only*. The refinement chain in `framework/refinement.rs`
   proves version-map equality.

What exists today is therefore exactly a **version refinement** and nothing
more. `store.apply` is unobservable to the proof.

## 2. Mental model

The existing proof is a **version refinement**: the store advances along the
right version sequence. We add a **value refinement** that runs parallel to it:
at each version, the store holds the right *value*. The two compose:

> version says *when*, value says *what*; together they give store-equality.

The reference value of object `o` at version `v` is `ref_val(log, o, v)`,
defined by recursion over the log exactly as `sequential_execution` is — the
`v`-th writer of `o` produces it, via `task_fn` applied to the (recursively
reference) values it read. `sequential_execution` must be **re-expressed in
terms of the same `task_fn`** so there is one definition of task behavior.
That shared `task_fn` is where determinism enters.

## 3. The log-free reframing (the crux)

The naive sketch puts the value clause directly into the per-object invariant:

```text
I_o(o) = exists v. auth_o.points_to(v) && store@[o] == ref_val(log, o, v)
```

This **cannot** work in the current architecture, for two reasons:

- **`AtomicInvariant`'s predicate is pure over `(K, V)`.** `ObjVersionPred::inv`
  (`framework/concurrent_ghost.rs`) sees only `key` and `inner`. It cannot
  reference the external `store@` at all.
- **`log` is not present anywhere in the runtime.** No runtime object — not
  `commit_effects_concurrent`, not `ObjInvariant` — carries the global log.
  `ref_val(log, …)` is inherently global (the value at `v` depends recursively
  on who wrote it and what they read), so embedding it in a per-object
  invariant forces threading `log` as ghost through every commit.

The version proof already solves the analogous problem the right way: the
invariants stay **local** (just "version ≥ INITIAL_VERSION"), and the
connection to `sequential_execution(log)` is made *post hoc at the spec level*
by `valid_execution_trace` + `lemma_inductive_n_tasks` (`framework/refinement.rs`)
— code that never runs.

**Decision (agreed): keep `I_o` log-free.** The invariant couples the store
permission's `value()` to the value token the committing permit carried —
purely local, no `log`, no `ref_val`. The
`store_value(o) == ref_val(log, o, v)` correspondence is proved in a
**separate spec-level value-trace lemma**, parallel to
`lemma_inductive_n_tasks`. This mirrors the existing separation of concerns
(local invariants + spec-level trace lemma) and is the most incremental path.

## 4. Forced design decision: tracked store permission

`apply` takes `&self` (`framework/store.rs`) because the store is shared across
worker threads behind `Arc`. We therefore **cannot** express its state change
with `old(self)` / `&mut self`. The only sound way to give a shared, concurrent
external object a verifiable write is a **tracked per-object store permission**
(PointsTo-style) that `apply` takes as `Tracked(&mut perm)` and whose `value()`
it updates.

That permission is the dual of the read-side value witness: the store's value
authority is **partitioned the same way access permits already are**, and rides
the permit. This is the VeriSMo / verified-memory-allocator pattern (tracked
permissions as separation-logic tokens across a trust boundary). It is the
load-bearing piece and belongs in the first implementation step.

`S::Value` currently has no `View`. `task_fn` / `ref_val` need a spec
representation of values, so we require `S::Value: View` (or supply a ghost
value-view).

## 5. The trusted `task.run` contract

The runtime is *parameterized over* tasks that satisfy a determinism contract;
we trust it at the user-code boundary and prove everything else relative to it:

```rust
exec fn run(&self, reads: &Map<ObjId, Value>) -> (writes: Map<ObjId, Value>)
    requires
        // each read observed the reference value of the version it read
        forall |o| self.reads.contains(o)
            ==> reads[o] == ref_val(log, o, self.read_version(o)),
    ensures
        // the task is exactly task_fn — deterministic, matches sequential_exec
        writes == task_fn(self.id, reads@),
        forall |o| writes.contains(o)
            ==> writes[o] == ref_val(log, o, self.write_version(o)),
```

The `writes == task_fn(...)` line *is* the determinism assumption made formal:
same inputs, same outputs, and those outputs are the same function
`sequential_execution` uses. The seam is `invoke_task_body_with_store`
(`verified_rt/task.rs`).

## 6. Incremental plan

The ordering closes the gap early (Phase 2) under a weak *local* coupling, then
layers the global `ref_val` story on top without touching the runtime again.
**Every phase keeps `verus-check.sh` at `0 errors`.** The verified-item count
grows as lemmas are added (baseline was `83 verified`); the invariant is that
no existing item ever regresses and no new `error`/`assume`/`admit` appears.

### Phase 0 — Confirm gap *(done)*

Empirically (`store.apply` commented → still 83/0) and structurally (§1).

**Acceptance criteria:**

- [x] `store.apply` commented out → `verus-check.sh` still reports `83 verified, 0 errors`.
- [x] `store.apply` restored; verification unchanged.
- [x] Root cause documented (§1, four structural facts).

### Phase 1 — Spec model gains values *(pure spec, no runtime change)*

The version model (`ExecutionState`, `DepState`, `abstraction`, all of
`refinement.rs`) is **not** modified: `abstraction()` maps the version-only
`DepState` to `ExecutionState`, so extending `ExecutionState` with values would
ripple destructively into the refinement proof. Instead the value layer lives
in a new additive module `framework/value_model.rs`, sharing task behavior with
the version model through one `task_fn`.

- New `framework/value_model.rs` introduces an abstract value type `V`, a
  deterministic `task_fn`, a `ValueState`, a value-execution recursion, and
  `ref_val(log, o, v)`.
- Sharing: `value_step` advances exactly `task_fn(...).dom()`, which is the same
  object set the version model advances as `write_set`. A well-formedness
  predicate ties `txn.write_set == task_fn(txn.task_id, reads).dom()`.
- `ref_val(log, o, v)` is defined by recursion over the log and proven to agree
  with the value-execution's value of `o` at the version `v` that `o` holds.

**Acceptance criteria:**

- [x] `task_fn` defined (deterministic by construction — it is a function); a
  `value_execution` over the log defined whose writes flow through `task_fn`.
  → `framework/value_model.rs`: `task_fn`, `value_step`, `value_execution`.
- [x] Version model (`ExecutionState` / `DepState` / `refinement.rs`) is
  **literally unmodified**; every existing version lemma passes unchanged.
  → only additions were `value_model.rs` + one `pub mod` line in `mod.rs`.
- [x] `value_step`'s version advancement coincides with the version model's
  `write_set` advancement (lemma: written object set `== task_fn(...).dom()`).
  → `lemma_value_step_versions_match_write_set` + `value_txn_matches_write_set`.
- [x] `ValueState.object_values` + `ref_val(log, o, v)` defined by recursion;
  a lemma proves `ref_val` agrees with `value_execution` at version `v`.
  → `ref_val` + `lemma_ref_val_matches_value_execution`.
- [x] Abstract value type / view in place; spec compiles.
  → generic value type `V` throughout `value_model.rs`.
- [x] `verus-check.sh`: `0 errors`, no existing item regressed (count ≥ 83).
  → `88 verified, 0 errors`; 25 cargo tests pass.

### Phase 2 — Make `store.apply` load-bearing via a trusted witness *(local coupling)*

**Design constraint discovered during implementation:** `AccessPermit` is a
field of the `AuthorityProtocol` `tokenized_state_machine!`
(`authority_protocol.rs`: `authority: Option<AccessPermit>`, `publish(p: AccessPermit)`). Carrying a value fragment *inside* `AccessPermit` would force a
generic tokenized state machine — high-risk and far from "bare-minimal".
Likewise, a `spec view()` on the shared `&self` `StoreHandle` whose value
"changes" across `apply` is **unsound** (a `&self` view is a fixed function of
`self`; claiming it changed lets Verus derive `false`).

The minimal sound coupling is therefore a **trusted witness token**: `apply`
returns a `StoreWitness<S::Value>` whose `store_map()` attests that the store
now maps each written object to the applied value. It is a *fresh* tracked
token (no `&self`-view claim), and it can be produced **only** by the trusted
`apply` — verified code cannot fabricate one (`Tracked::assume_new` is rejected
outside `external_body`). `commit_effects_concurrent` surfaces the witness in
its return, with a postcondition stating the store reflects the writes. That
postcondition is unsatisfiable without `apply` actually running — the store is
no longer decoupled from the proof. Persisting the witness across versions /
gating it by the committed version is deferred to Phases 4–5.

**Acceptance criteria:**

- [x] `StoreHandle::apply` returns `Tracked<StoreWitness<S::Value>>` whose
  `store_map()` is *ensured* to map each written object to its value; the
  witness is the new, audited TCB line. → `framework/store.rs`.
- [x] `commit_effects_concurrent` returns `(AccessPermitList,     Tracked<StoreWitness<S::Value>>)` and *ensures* the store reflects exactly
  the applied writes (value coupling), alongside the existing version
  postconditions. → `framework/concurrent_boundary.rs`.
- [x] **Regression of the gap:** the witness cannot be reconstructed without
  `apply`. Fabricating it in verified code (`Tracked::assume_new()`) is a
  hard verification error: *"`Tracked::assume_new` is not supported"*. Thus
  removing `store.apply` breaks the proof. (Contrast Phase 0, where removing
  it changed nothing.)
- [x] `verus-check.sh` green with `store.apply` present (`88 verified, 0     errors`); 25 cargo tests pass.
- [x] `verus-tcb.md` updated with the `StoreWitness` / `apply` postcondition.

### Phase 3 — Trusted `task.run` contract

- Wire the determinism hypothesis (§5): `run`'s `ensures writes == task_fn(...)`
  and reads observe `ref_val`. Discharge `commit_effects`' new value
  precondition from it. No runtime restructure.
- **Gate:** 83/0 + obligations green.

Note (log-free): the `ref_val` clauses of §5 are *log-dependent* and so are
deferred to the spec-level Phase 5. The runtime contract is the local
determinism form: the body's writes are `task_fn(task_id, reads)` of the values
it read.

**Acceptance criteria:**

- [x] The user-code seam `invoke_task_body_with_store` carries the determinism
  contract: each written value equals `task_fn(task_id, reads)[obj]`, with
  `reads` the (ghost) map of observed values. → `verified_rt/task.rs`.
- [x] The chain closes **with no `assume`/`admit`**: after commit,
  `run_registered_task_concurrent` proves `store_witness.store_map()[o] ==     task_fn(task_id, reads)[o]` for every written `o` — Phase 2 coupling ∘
  Phase 3 determinism = the store holds the deterministic function of reads.
- [x] Trust delta is exactly the determinism contract on the **pre-existing**
  `external_body` seam — no new `external_body`/`assume_specification`.
- [x] `verus-check.sh` green (`88 verified, 0 errors`); 25 cargo tests pass.

### Phase 4 — Read-side witness through `AuthorityCell`

- Extend the permit handoff payload (`publish_permit` / `wait_and_take`,
  `verified_rt/authority_cell.rs`) so the producer deposits
  `store@[o] == ref_val(o, v)` and the consumer withdraws it, establishing
  `run`'s read precondition.
- **Single-consumer assumption:** current design takes prior cells exactly once,
  so the witness can be a single (non-fractional) deposit/withdraw. Allowing
  multiple concurrent readers of a version would require a shared/fractional
  read permission — a real complication, flagged here, not deferred silently.
- **Gate:** 83/0 + obligations green; add the witness to the trust table in
  `verus-tcb.md`.

Log-free realization: the witness value is `committed_store_value(obj, version)` — a pure function of `(obj, version)`, well-defined because writes to
an object are serialized by its access-permit chain. Phase 5 connects it to
`ref_val`. `StoreSlotWitness::value()` is *defined* as this, so a withdrawn
witness directly gives the value to be read.

**Acceptance criteria:**

- [x] `AuthorityCell::publish_permit` / `wait_and_take` carry a
  `StoreSlotWitness<V>`: the producer deposits it (via `project_slot` of the
  post-commit `StoreWitness`), the consumer withdraws it. Threaded through
  both reverse-iteration loops in `run_registered_task_concurrent` and the
  initial seeding in `pre_publish_initial_cells`. → `verified_rt/`.
- [x] The withdrawn witnesses discharge the **read** precondition: they are
  passed to `invoke_task_body_with_store`, whose contract ensures the body's
  observed `reads` equal the witnessed `committed_store_value` for each slot
  — closing read → `task_fn` → commit → deposit-successor.
- [x] Single-consumer assumption stated in `verus-tcb.md`; the
  multi-reader/fractional-permission limitation recorded as a known gap.
- [x] `verus-check.sh` green (`89 verified, 0 errors`); 25 cargo tests pass;
  trust table updated.

### Phase 5 — Global value-trace lemma *(pure spec)*

- Parallel to `lemma_inductive_n_tasks`: prove the per-object *local* couplings
  compose to `store_value(o) == ref_val(log, o, v)`, then to full
  **store-equality** = version refinement ∘ value refinement.
- This is where "version + value ⇒ store determinism" lands as a top-level
  theorem.
- **Gate:** 83/0 + new theorem green.

**Acceptance criteria:**

- [x] `valid_value_trace` + `lemma_value_trace_matches_prefix` (parallel to
  `valid_execution_trace` / `lemma_inductive_n_tasks`), plus
  `lemma_ref_val_matches_value_execution`, compose the per-step couplings
  into `store_value(o) == ref_val(log, o, v)`. → `framework/value_refinement.rs`.
- [x] `theorem_store_determinism` composes version refinement ∘ value
  refinement: the store's versions match `sequential_execution(tlog)` **and**
  every object holds `ref_val` at its reached version. The bridge
  `lemma_value_versions_refine_sequential` proves the value model's versions
  equal the version model's under `logs_correspond`.
- [x] Proof is non-circular and `log`-free at runtime (spec-level only), exactly
  like `refinement.rs`'s `valid_execution_trace` reconstruction.
- [x] `verus-check.sh` green including the new theorem (`94 verified, 0     errors`); 25 cargo tests pass; clippy clean.

## 7. Trust-surface impact

Net TCB growth is two audited lines plus one contract, all at legitimate
boundaries:

- `StoreHandle::apply` / `read` postconditions over the tracked store
  permission (the key-value store correctly performs writes/reads) — Phase 2.
- The `task.run` determinism contract (user task code is deterministic and
  matches `task_fn`) — Phase 3.

Everything above these boundaries — that the written value equals
`ref_val(o, v+1)`, and that the store globally matches `sequential_execution` —
is **proved**, not assumed.

## 8. Integration status (2026-08-09, post-Option B)

Landed on `verus` (ported from the `value-refinement` branch, reconciled with
the Option B verified handoff):

- **Phase 1-2 (the load-bearing witness).** `StoreWitness` +
  `StoreHandle::apply` returning it with the written-values postcondition
  (`framework/store.rs`); `commit_effects_concurrent` returns
  `(AccessPermitList, Tracked<StoreWitness<V>>)` with the value-coupling
  ensures (`framework/concurrent_boundary.rs`). Deleting `store.apply` now
  breaks verification — the section-1 gap is closed.
- **The spec-level value layer.** `framework/value_model.rs`
  (`ValueState`/`value_step`/`value_execution`, `task_fn`, `ref_val`) and
  `framework/value_refinement.rs` (`valid_value_trace`, `logs_correspond`,
  `theorem_store_determinism`), verified as-is.

Deferred (documented, not landed):

- **Per-slot witness threading** (`StoreSlotWitness` through
  `publish_permit`/`wait_and_take` and the trusted `task.run` determinism
  contract on `invoke_task_body_with_store`). The original branch threaded
  the slot witness through the *pre-Option-B* handoff, whose take side
  fabricated tracked state with `Tracked::assume_new` — reintroducing that
  would undo Option B's headline win (`assume_new` deleted from the handoff).
  The Option-B-compatible design is to make the `AuthorityProtocol` storage
  hold `(AccessPermit, StoreSlotWitness<V>)` so deposit/withdraw carry the
  value evidence under the same verified one-shot discipline; that
  genericizes the SM/cell/VDC over `V` and is left as future work. Until
  then, `theorem_store_determinism`'s `valid_value_trace` hypothesis has no
  runtime carrier (it is exercised at spec level only), mirroring how the
  version-side premise 5 is documented in `REFINEMENT_PLAN.md`.

Trust-surface delta of this integration: `StoreWitness`
(`external_body` tracked struct + `uninterp store_map`) minted inside the
already-trusted `StoreHandle::apply` (one `Tracked::assume_new` inside that
trusted body); `StoreSlotWitness`/`project_slot`/`committed_store_value`
exist but are unused by the runtime path until the threading lands. No
change to the handoff-path trust story.
