# TSM Authority Refactor Plan

Date: 2026-04-15
Target branch: `verified-permit-pass-tsm` (forked from `verified-permit-pass`)
Baseline: `verified-permit-pass` HEAD (`f4eed27`)

## 1. Motivation

The current `AuthorityCell` design uses raw `AtomicInvariant` + proof-fabricable
`PublishCap` / `TakeCap` ghost structs. Consequences:

- Two `assume(false)` statements in `publish_permit` / `take_waited_permit`
  carry the one-shot linearity facts instead of the token types.
- `materialize_issued_publish_cap` / `materialize_issued_take_cap` let any
  crate-internal code fabricate a cap for any `(slot, auth_id)`.
- A parallel `pending_take_caps: Map<(ObjId, SeqNum), TakeCap>` and the
  `pending_take_caps_match_registered` invariant must be carried through the
  VDC to paper over the hole — ~600 lines of correspondence proofs in
  `vdc_exec.rs` + threaded predicates in `task.rs`.

The `verus-concurrency` skill prescribes the missing layer: a VerusSync
(`tokenized_state_machine!`) protocol that generates linear tokens and uses
`storage_option` / `storage_map` for the `WritePermit` payload. This refactor
rebuilds `AuthorityCell` on that layer.

## 2. Goals

- **Trust:** remove both `assume(false)` in `authority_cell.rs` and the
  `materialize_issued_*` escape hatches.
- **Volume:** delete `pending_take_caps`, `pending_take_caps_match_registered`,
  and the cascade of `*_seq_for_slots` / alignment lemmas that only exist
  because caps are proof-fabricable.
- **Reusability:** expose a real one-shot handoff substrate any pessimistic
  backend can reuse without inheriting the VDC-level invariant.

Target metrics (measure against baseline):

| Metric | Baseline | Target |
|---|---|---|
| `external_body` items in `verified_rt/` | 14 | ≤ 12 |
| `assume(false)` in `verified_rt/` | 2 | 0 |
| `materialize_issued_*` escape hatches | 2 | 0 |
| LOC in `verified_rt/task.rs` | 1910 | ≤ 1100 |
| LOC in `verified_rt/vdc/vdc_exec.rs` | 1662 | ≤ 1100 |
| LOC in `verified_rt/authority_cell.rs` | 262 | ~300 (SM adds some) |
| Total verified_rt LOC | ~4700 | ≤ 3000 |
| Verus verified count | 66 | ≥ 66 |
| `cargo test` | 23 pass | 23 pass |

## 3. Design Decisions

**Sharding: per-cell instance.** One `tokenized_state_machine!` instance per
`(ObjId, SeqNum)` slot. Not per-object — per-slot maps directly onto the
existing `DashMap<(u64,u64), Arc<AuthorityCell>>` so the runtime structure is a
drop-in replacement. Per-object SM is a stretch goal for a later PR.

**Protocol sketch (`AuthorityProtocol`):**

```rust
tokenized_state_machine!{ AuthorityProtocol {
    fields {
        #[sharding(constant)]       slot:      (ObjId, SeqNum),
        #[sharding(constant)]       auth_id:   int,
        #[sharding(variable)]       phase:     CellPhase,     // Pending | Ready | Taken
        #[sharding(storage_option)] authority: Option<WritePermit>,
        #[sharding(option)]         publish_cap: Option<()>,
        #[sharding(option)]         take_cap:    Option<()>,
    }
    init!{ new(slot, auth_id) { ... phase = Pending; authority = None;
                                     publish_cap = Some(()); take_cap = Some(()); } }
    transition!{ publish(p: WritePermit) {
        require phase is Pending;
        remove publish_cap -= Some(());
        deposit authority += Some(p);
        update phase = Ready;
    }}
    transition!{ take() {
        require phase is Ready;
        remove take_cap -= Some(());
        withdraw authority -= Some(let p);
        update phase = Taken;
    }}
    #[invariant] pub fn wf(&self) -> bool {
        (self.phase is Ready) <==> self.authority is Some
        && (self.phase is Ready ==> self.authority->Some_0.wf()
            && self.authority->Some_0.obj == self.slot.0
            && self.authority->Some_0.version() == self.slot.1
            && self.authority->Some_0.auth_id == self.auth_id)
    }
}}
```

**Cell wrapper:** `AuthorityCell = { inst: Tracked<Instance>, signal: TrustedNotify }`.
`publish_permit(permit, publish_cap_token) -> ()` performs `inst.publish(permit, publish_cap_token)` then `signal.notify_one()`. `wait_and_take(take_cap_token) -> WritePermit` calls `signal.wait()` then `inst.take(take_cap_token)`.

**What's trusted after:** only `TrustedNotify` (Mutex+Condvar), `TrustedVdc`
(DashMap wrapper), and the trust items already called out for store/pool. The
"wait returns only after publish" ordering from `TrustedNotify` is the single
non-SM fact the cell relies on — same as today, minus the fabrication hole.

## 4. Phases

Each phase is an atomic commit. Re-run `scripts/verus-check.sh` + `cargo test`
at the end of every phase.

### Phase 0 — Branch and baseline [ ]

- [ ] `git checkout -b verified-permit-pass-tsm verified-permit-pass`
- [ ] Record baseline metrics (LOC, verified count, trust items) in `docs/tsm-authority-refactor-metrics.md`.
- [ ] No code changes.

### Phase 1 — Protocol definition [ ]

- [ ] Add `verified_rt/authority_protocol.rs` with the `tokenized_state_machine!` above.
- [ ] Prove `#[invariant] wf` + admissibility for each transition. Use
  `verus-concurrency` skill guidance: split invariant into small clauses
  (phase agreement, storage agreement).
- [ ] No integration yet; verified in isolation.
- [ ] Acceptance: new module compiles under Verus, all SM proofs close.

### Phase 2 — Cell wrapper on top of SM [ ]

- [ ] Rewrite `verified_rt/authority_cell.rs`:
  - `AuthorityCell` stores `Tracked<Instance>` + `TrustedNotify`.
  - `new(slot, auth_id)` returns `(Arc<AuthorityCell>, Tracked<PublishCapToken>, Tracked<TakeCapToken>)` where the tokens are the SM-generated linear tokens.
  - `publish_permit` / `wait_and_take` as described in §3.
- [ ] Delete: `CellState` enum, `CellPayloadPred`, `CellInvariant`,
  `PublishCap`/`TakeCap` ghost structs, all `issued_*` spec fns,
  `materialize_issued_*`, `lemma_*_extensionality`,
  `take_waited_permit` proof fn, both `assume(false)` branches.
- [ ] Keep `wait_on_prior_cells_untyped` (just a loop over `wait()`).
- [ ] Acceptance: `authority_cell.rs` verifies with 0 `assume(false)` and 0 `external_body` other than the `wait()` delegation to `TrustedNotify`.

### Phase 3 — VDC integration [ ]

- [ ] `TrustedVdc::get_or_create` becomes two methods:
  - `get_or_create_for_publish(slot, auth_id) -> (Arc<AuthorityCell>, Tracked<PublishCapToken>)` — returns a freshly minted publish cap when the cell is new; returns existing cell + already-stored publish cap ONLY if one was parked (see note).
  - `get_or_create_for_take(slot, auth_id) -> (Arc<AuthorityCell>, Tracked<TakeCapToken>)` — symmetric for take side.
  - Note: because cells can be created from either side first, the VDC must store one cap (the side not claimed yet) inside the DashMap entry alongside the `Arc<AuthorityCell>`. This is a small trusted bookkeeping step replacing the entire `pending_take_caps` map.
- [ ] Rewrite `register_handles_primitive`: iterate obj_versions once, for each
  non-initial prior slot claim a take-cap, for each next slot claim a publish-cap.
- [ ] Delete:
  - `pending_take_caps: Map<(ObjId, SeqNum), TakeCap>` field in `TrustedVdcState`.
  - `pending_take_caps_match_registered` predicate and all its lemmas.
  - `take_cap_seq_for_slots`, `publish_cap_seq_for_slots`, and their
    `lemma_*_len` / `lemma_*_entry` helpers.
  - `take_take_caps_for_slots`, `insert_take_caps_for_slots`.
  - `lemma_prior_slots_match_pending_take_caps`,
    `lemma_next_slots_are_fresh_after_take`,
    `lemma_inserted_next_caps_match_auth_ids`,
    `lemma_pending_take_caps_after_verified_rt_registration`,
    `lemma_untouched_obj_forward`, `lemma_preserved_slot_backward`,
    `lemma_old_registered_transition_facts`.
- [ ] `VerifiedRtExecHandleBundle.prior_take_caps` / `.next_publish_caps`
  become `Seq<Tracked<TakeCapToken>>` / `Seq<Tracked<PublishCapToken>>`
  (actual SM tokens, not ghost structs).
- [ ] Acceptance: vdc_exec.rs ≤ 1100 LOC, no `pending_take_caps` references in tree.

### Phase 4 — Task integration [ ]

- [ ] In `run_registered_task_concurrent`: each prior cell wait + take becomes
  one `cell.wait_and_take(take_cap)` returning the `WritePermit` directly. No
  `materialize_task_write_permits_rec`, no credit reification, no inv Seq.
- [ ] Each next cell publish becomes `cell.publish_permit(advanced[i], publish_cap[i])`. Simple forward index loop.
- [ ] Delete from `task.rs`:
  - `materialize_task_write_permits_rec` (1100 → 0 lines)
  - `materialize_open_invariant_credits`, `materialize_cell_invariants`
  - `publish_successor_suffix_aligned` + the suffix-skip loop invariant in `publish_successor_cells` (replace with forward-index invariant)
  - `cells_align_with_auth_ids`, `take_caps_align_with_auth_ids`,
    `publish_caps_align_with_auth_ids`, `bundle_caps_match_task`,
    `permits_align_with_obj_versions` and their entry lemmas
    (reduce to one `bundle_wf` predicate exposing what's needed).
  - All `lemma_*_align_with_*_{from_seq,entry}`.
  - `lemma_reassemble_materialized_write_permits`,
    `lemma_initial_permit_map_matches_prefix`, `lemma_initial_task_objs_prefix`,
    `lemma_prior_slot_seq_prefix`, `lemma_task_spec_prefix_wf`, and the
    `lemma_task_invariant_seq_*` cluster (only needed by the deleted recursion).
- [ ] Acceptance: task.rs ≤ 1100 LOC.

### Phase 5 — Unify initial / non-initial acquisition [x]

- [ ] At `ConcurrentRtState` init, create one `(obj, INITIAL_VERSION)` cell per
  object already in `Ready(initial_permit)` state (publish transition runs at
  setup; task code only ever takes).
- [ ] Delete:
  - `ConcurrentRtState.write_permit_pool`
  - `initial_task_objs`, `initial_permit_map_matches_task`,
    `invariant_auth_ids` (simplify to direct cell lookup),
    `initial_permits: Tracked<Map<ObjId, WritePermit>>` in
    `ConcurrentTaskRegistration`.
  - The `if last.1.value == INITIAL_VERSION` branching in task.rs
    (already deleted in phase 4 along with the recursion, but double-check
    no reappearances).
- [ ] `register_task_concurrent` no longer splits initial vs waited acquisition.
- [ ] Acceptance: one acquisition path; `state.rs` simplified; tests still green.

### Phase 6 — Verify `register_handles_primitive` [ ]

- [ ] Back `registered_view()` with a ghost map of instances rather than `uninterp spec`. This lets `register_handles_primitive` become verified (or at least shrink its trusted postcondition surface).
- [ ] Stretch goal; can be deferred if proof cost explodes. If deferred,
  keep `external_body` but document why.

### Phase 7 — Cleanup + metrics [x]

- [ ] Update `docs/verus-tcb.md` inventory.
- [ ] Record final metrics in `docs/tsm-authority-refactor-metrics.md`.
- [ ] Update `docs/pessimistic-authority-cell-design.md` status section:
  replace the "transitional slot-local trusted shell" caveat with the TSM
  reality.
- [ ] Run benches; note any regression (SM transition overhead should be
  proof-only, but verify).
- [ ] Acceptance: all metric targets in §2 hit or documented waivers; PR ready.

## 5. Risks and Mitigations

- **`storage_option` ergonomics with `Arc<AuthorityCell>`.** The cell is
  shared across publisher and waiter threads; the SM instance must be shared
  too. Expect `Arc<Instance>` pattern; prior art: verified-node-replication,
  anvil. *Mitigation:* Phase 1 proves the pattern in isolation before any
  integration.

- **Race between first publish-side and first take-side access to a cell.**
  Today both call `get_or_create`. Whoever creates the cell must also hold
  the cap the other side doesn't need. *Mitigation:* store the "other
  side's" cap inside the DashMap entry alongside the `Arc<AuthorityCell>`.
  This is a small trusted handoff (~30 lines of `external_body`) replacing
  the 600-line `pending_take_caps` apparatus — net win.

- **Namespace conflicts when opening the cell invariant from publish and
  take paths.** The `verus-concurrency` skill flags this. *Mitigation:*
  each cell instance gets a unique namespace derived from `(obj, seq, auth_id)`; no invariant is opened across calls.

- **TSM refactor reveals the design needs per-object, not per-slot.** If
  so, Phase 2 produces a working-but-suboptimal version and a follow-up PR
  re-shards. Don't block the trust-reduction win on the per-object
  rearchitecture.

## 6. Out of Scope

- Optimistic-runtime substrate (design doc §10).
- Second pessimistic backend (design doc §11 Phase 4).
- Replacing `TrustedNotify` with a verified blocking primitive.
- Verifying `TrustedVdc` `DashMap` contents (separate trust-reduction track).

## 7. Progress Log

_Update this section as phases complete._

- [x] Phase 0 — Branch + baseline recorded
- [x] Phase 1 — `AuthorityProtocol` SM; 83 verified
- [x] Phase 2 — `AuthorityCell` on SM; 0 `assume(false)`
- [x] Phase 3 — VDC integration; `pending_take_caps` deleted; `vdc_exec.rs` 497 LOC
- [x] Phase 4 — `task.rs` 759 LOC (−1151 from baseline)
- [x] Phase 5 — Initial/non-initial unified via `pre_publish_initial_cells`; `write_permit_pool` removed
- [ ] Phase 6 (stretch) — deferred; see metrics doc for rationale
- [x] Phase 7 — TCB, metrics, and design-doc updated; 83 verified, 25 tests pass
