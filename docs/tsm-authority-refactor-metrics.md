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
| Phase 2 — Cell wrapper on SM | ✅ | `authority_cell.rs` 160 LOC, 0 `assume(false)` |
| Phase 3 — VDC integration | ✅ | `vdc_exec.rs` 453 LOC, `pending_take_caps` deleted |
| Phase 4 — Task integration | ✅ | `task.rs` 894 LOC (≤1100), 84 verified, 0 errors |
| Phase 5 — Unify initial/non-initial | ☐ | |
| Phase 6 — Verify register_handles_primitive (stretch) | ☐ | |
| Phase 7 — Cleanup + final metrics | ☐ | |

## Target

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
