# TSM Authority Refactor — Metrics

## Baseline (branch `verified-permit-pass` @ f4eed27)

| Metric | Value |
|---|---|
| `external_body` items in `verified_rt/` | 14 (exec-relevant; 27 raw grep incl. debug helpers) |
| `assume(false)` in `verified_rt/` | 2 (`authority_cell.rs:208`, `authority_cell.rs:242`) |
| `materialize_issued_*` escape hatches | 2 (`materialize_issued_take_cap`, `materialize_issued_publish_cap`) |
| LOC `verified_rt/authority_cell.rs` | 262 |
| LOC `verified_rt/task.rs` | 1910 |
| LOC `verified_rt/vdc/vdc_exec.rs` | 1662 |
| LOC `verified_rt/state.rs` | 219 |
| Total `verified_rt/` LOC (above 4 files) | 4053 |
| Verus verified count | 66 |
| `cargo test` | 23 pass |

## Phase Completion

| Phase | Status | Notes |
|---|---|---|
| Phase 0 — Branch + baseline | ✅ | Branch: `verified-permit-pass-tsm` |
| Phase 1 — Protocol definition | ✅ | `authority_protocol.rs` verifies crate-wide; explicit phase token wrapped by `AuthorityInstance` for Phase 2 |
| Phase 2 — Cell wrapper on SM | ✅ | `authority_cell.rs` 154 LOC, 0 `assume(false)` |
| Phase 3 — VDC integration | ✅ | `vdc_exec.rs` 497 LOC, `pending_take_caps` deleted |
| Phase 4 — Task integration | ✅ | `task.rs` 759 LOC (≤1100 ✓), initial-version recursion deleted |
| Phase 5 — Unify initial/non-initial | ✅ | `write_permit_pool` removed from `ConcurrentRtState`; `pre_publish_initial_cells` introduced; 83 verified, 25 tests pass |
| Phase 6 — Verify register_handles_primitive (stretch) | ⏸ deferred | See rationale below |
| Phase 7 — Cleanup + final metrics | ✅ | TCB, design doc, and metrics updated |

### Phase 6 deferral rationale

`registered_view()` is already mirrored by `TrustedVdcState.registered` through
`state_matches`, and all call sites use `state.registered` directly.
Restructuring `register_handles_primitive` to take `Tracked<&mut TrustedVdcState>`
and update the ghost map inline would rearrange the trust rather than eliminate it:
the concrete DashMap/ghost-map synchrony still requires a trusted postcondition,
and no Verus primitive for concurrently-observed map contents is available.
The deferral is noted in the TCB as open trust-reduction work.

## Target vs Actual

| Metric | Baseline | Target | Actual | Status |
|---|---|---|---|---|
| `external_body` items in `verified_rt/` (exec-relevant, non-debug) | 14 | ≤ 12 | 17 | ⚠ waiver — see note |
| `assume(false)` in `verified_rt/` | 2 | 0 | 0 | ✅ |
| `materialize_issued_*` escape hatches | 2 | 0 | 0 | ✅ |
| LOC `verified_rt/task.rs` | 1910 | ≤ 1100 | 759 | ✅ |
| LOC `verified_rt/vdc/vdc_exec.rs` | 1662 | ≤ 1100 | 497 | ✅ |
| LOC `verified_rt/authority_cell.rs` | 262 | ~300 | 154 | ✅ |
| Total `verified_rt/` LOC (all 11 files) | ~4700 | ≤ 3000 | 2759 | ✅ |
| Verus verified count | 66 | ≥ 66 | 83 | ✅ |
| `cargo test` | 23 pass | 23 pass | 25 pass | ✅ |

### `external_body` waiver

The ≤12 target assumed Phase 6 would eliminate one or two `uninterp spec` / ghost-map
seams in `vdc_exec.rs`. With Phase 6 deferred the actual count is 17. The net
increase over baseline (+3) is explained by the SM-based cell design:
`publish_permit` and `wait_and_take` are now explicit `external_body` boundary
points (replacing inline `assume(false)` that lived inside nominally-verified code
in the baseline), and `pre_publish_initial_cells` was added in Phase 5.
The **quality** of trust improved substantially: the two `assume(false)` are gone,
the `materialize_issued_*` fabrication holes are gone, and the 600-line
`pending_take_caps` apparatus is gone.

### Full `verified_rt/` LOC breakdown (Phase 5 final)

| File | LOC |
|---|---|
| `authority_cell.rs` | 154 |
| `authority_protocol.rs` | 283 |
| `mod.rs` | 60 |
| `pool.rs` | 139 |
| `signal.rs` | 68 |
| `state.rs` | 162 |
| `store.rs` | 34 |
| `task.rs` | 759 |
| `vdc.rs` | 28 |
| `vdc/vdc_exec.rs` | 497 |
| `vdc/vdc_model.rs` | 575 |
| **Total** | **2759** |
