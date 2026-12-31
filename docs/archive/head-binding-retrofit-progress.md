# Progress: head-binding retrofit (`docs/archive/head-binding-retrofit.md`)

> The [archive index](README.md) maps the former controller files to current modules.
> Historical record: the design and verification status below describe an earlier implementation.
> See [the runtime contract](../../framework/spec/runtime.rs) for the result that supersedes `theorem_runtime_re_count`.
> The [trust inventory](../verus-tcb.md) and [task contract](../task-semantics.md) list the assumptions about shared storage.

**Session:** 2026-06-04 (overnight autonomous run).
**Branch:** `version-refinement-mechanization`. **Not pushed.**

## Status summary

| Phase | What | Result |
|-------|------|--------|
| 1 — grow `ConcurrentRtState` | `terminal_permits` field, `head()`, extended `wf()`, empty-init | ✅ landed, verus green |
| 2 — re-anchor the theorem | theorem consumes `&ConcurrentRtState`, projects `head()`; free-map helpers deleted | ✅ landed, verus green |
| 3 — acquisition wiring | retain terminal `take_cap`, post-`join` verified withdraw | ⛔ **blocked — not implemented** (see below) |
| 4 — optional cleanup | — | not started (Phase 3 is the prerequisite) |

**Final verification at HEAD:** `scripts/verus-check.sh` → **84 verified, 0 errors**
(baseline was 84). `cargo test` → **25 passed, 0 failed**.

**Commits this session** (local only):

- `eb55349` Phase 1 — grow ConcurrentRtState with terminal_permits
- `5ed6f10` Phase 2 — re-anchor theorem on held terminal batons
- (this doc)

## What Phases 1–2 actually closed

The original `theorem_runtime_refines_sequential` took a **free**
`terminal_permits: Map<ObjId, WritePermit>` and built the abstract head from it.
You could hand it *any* map. After Phase 2 the theorem takes
`tracked conc_state: &ConcurrentRtState` and projects `conc_state.head()`. Because
`WritePermit` is a `tracked`, unforgeable resource, the caller can no longer pass a
fabricated map — it must present **held tracked batons**. That closes the "hand it
any map" typing hole (premise 6 / Edge 1).

Layering note: the theorem moved from `framework/refinement.rs` to
`verified/pes/spec.rs`, because it now consumes the layer-2 `ConcurrentRtState`;
`framework/` (layer 1) must not depend on `verified/pes/`. It calls down into the
unchanged `framework::refinement::lemma_runtime_refines_sequential` for the
per-object algebra. The map-assembly glue lemma the plan flagged was **not needed**
— `head()` is the same `Map::new` projection the old `harvested_head` used, so the
existing proof algebra carried over verbatim.

**Honesty caveat (important):** nothing yet *populates* `terminal_permits` from a
real run — the constructor sets it empty and Phase 3 (the populating step) is
blocked. So today the theorem's only sound instantiation is the empty head
(`write_count == 0` everywhere). Phase 2 made the theorem's **contract** honest
(unforgeable held batons, not a free map); it did **not** yet make it *exercised*
by the runtime. That last mile is exactly Phase 3.

## Why Phase 3 is blocked (architectural, not a proof-engineering snag)

Phase 3 of the plan rests on this claim (plan §Part 1 + §TCB):

> After `join`, withdraw the baton from the terminal cell using the retained
> `take_cap` via a **verified** `AuthorityProtocol::take` — **not** the trusted
> `wait_and_take`. "The harvest adds no new trusted boundary."

Reading the actual runtime, that verified withdraw **cannot run** as the code
stands. Three independent blockers:

### B1 — no verified path extracts a real terminal `WritePermit`

The real baton is transported **entirely through the trusted boundary**:

- `AuthorityCell::publish_permit` (`authority_cell.rs:90`) is `external_body` and
  only calls `signal.notify_one()`. It **does not** run the SM `publish`
  transition, so the SM's `storage_option authority` is **never deposited** and the
  cell's `AuthorityInstance` phase stays `Pending` forever.
- `AuthorityCell::wait_and_take` (`authority_cell.rs:116`) is `external_body` and
  produces the permit via `Tracked::assume_new()` over `TrustedNotify`.

The verified `AuthorityInstance::take` (`authority_protocol.rs:247`) the plan names
requires (a) **holding** the cell's `AuthorityInstance`, which is private inside
`AuthorityCell` (`ai: Tracked<…>`, "never accessed after creation"), and (b) phase
`== Ready`, which only a verified `publish` deposit produces. Neither holds. So the
**only** runtime way to get a terminal baton out of its cell is the trusted
`wait_and_take` — i.e. exactly the boundary the plan says to avoid. There is no
verified, no-new-trust extraction available.

### B2 — tracked state cannot cross `join` today

`PoolHandle::join` (`pool.rs:60`, `assume_specification`) returns only the user
value `T`. Tracked state (and any would-be terminal batons) moved into the worker
closure by `pool.submit(move || …)` (`task.rs:742`) is **dropped on the worker
thread**. There is no carrier to bring batons back to the dispatcher at quiescence.
Building one means threading tracked `WritePermit`s out through `TrustedPool` /
`crossbeam-channel` / `thread::spawn` join — squarely inside, and expanding, the
trusted pool boundary.

### B3 — there is no harvest site to wire into

`spawn_task_verified_concurrent` (`task.rs:673`) is **per task** and returns a
`PoolHandle`; `conc_state: &mut ConcurrentRtState` is threaded with postcondition
`conc_state.invariants@ == old(conc_state).invariants@` (unchanged). There is no
verified post-`join` dispatcher loop over objects (the only `join`s are in
`tests/verified/pes.rs` / `tests/verified/harness.rs`, exec-only). The retained terminal `take_cap`
does sit in the trusted `TrustedVdc` DashMap entry
(`vdc_exec.rs:317-338`, `register_handles_primitive` is `external_body`) — but
reaching it and the cell from a verified harvest is itself inside that trusted
boundary.

### Net

Implementing Phase 3 in the current architecture forces one of:

1. `assume` / fabricate the terminal `WritePermit` — forbidden by the run's gate;
   makes the result unsound.
1. Harvest via the trusted `wait_and_take` on the terminal cell — works and would
   discharge the per-object version premise from the cell's slot postcondition, but
   **rests on `TrustedNotify`**, contradicting the plan's "no new trust / verified
   `take`, not `wait_and_take`" promise. It reuses (does not add) an existing
   `external_body`, but it is the boundary the plan explicitly rules out.
1. A real redesign so the SM `authority` storage actually carries the baton and
   tracked state survives `join` — this is effectively the heavier
   `docs/archive/tokenized-gsm-plan.md` tokenized-SM rewrite, not the "lightweight option (i)"
   this retrofit was scoped as.

Per the run's stuck protocol (and the plan's own R1/R2/R3 risk notes — R1 "confirm
the dispatcher holds that slot's take_cap": it does **not**, the cap lives in the
trusted DashMap), I stopped rather than hack it. **Phases 1–2 are committed and
green; Phase 3 is left unimplemented and sound.**

## Recommendation for the next session

The plan's "lightweight, no-new-trust" framing for Phase 3 does not match the
runtime: the baton transport is trusted (B1) and ghost can't cross `join` (B2).
Realistic options, in order of trust honesty:

1. **Accept a trusted harvest, document it.** Add a verified post-`join` harvest
   that calls `wait_and_take` on each terminal cell `(obj, registered_view[obj])`
   to populate `terminal_permits`, and **revise the plan's TCB section** to admit
   the harvest reuses the existing `TrustedNotify` boundary (no *new*
   `external_body`, but it is trusted). This is the smallest path that actually
   *exercises* the Phase-2 theorem from a run. Requires building the harvest
   orchestration (B3) and a carrier for the terminal cells/caps out of the DashMap.
1. **Go to `docs/archive/tokenized-gsm-plan.md`.** Make the version map a
   `tokenized_state_machine!` whose held token *is* the value; then the SM storage
   genuinely carries the baton and the binding is generated. Heavier, but it is the
   only route to a *verified* (non-trusted) terminal withdraw.

Either way, `head()` is the same projection (the plan's forward-compat claim holds),
so Phases 1–2 are not wasted.
