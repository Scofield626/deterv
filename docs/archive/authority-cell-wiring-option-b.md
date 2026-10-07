# AuthorityCell Wiring Plan (Option B): drive the real SM through a one-shot ghost channel

> Historical record: the design and verification status below describe an earlier implementation.
> The former `theorem_runtime_re_count` proof path has been superseded by `TrustedVdcState::finish`.
> See the current [trust boundary](../verus-tcb.md) and [task contract](../task-semantics.md) for the version/completion theorem and assumptions about shared store state.

**Status:** plan only. **Refined 2026-06-04** — see
[Refinement: why this is mandatory](#refinement-2026-06-04-why-this-is-mandatory-not-just-nicer)
for the soundness argument, the corrected trust delta, and the shortcut that does
**not** work.
**Date:** 2026-06-04.
**Goal:** make `AuthorityCell::wait_and_take` return a `WritePermit` that was
**withdrawn from live SM storage** via the verified `take` transition, instead of
fabricating it with `Tracked::assume_new()`. Success = the permit's
well-formedness (`wf`, slot, version, `auth_id`) is **proven** from the SM
invariants, and the residual trust collapses to a single, reusable one-shot
ghost-channel contract.

This is the lighter sibling of Option A (verified lock invariant). It is the
*principled intermediate* that makes the `AuthorityProtocol` SM real; it does
**not** reach liveness-only trust. See [Trust delta](#trust-surface-delta) and
[Why not Option A here](#relationship-to-option-a).

Related: [pessimistic-authority-cell-design.md](pessimistic-authority-cell-design.md),
[harvest-wiring-plan.md](harvest-wiring-plan.md) (consumes the terminal permit this
plan makes withdrawable), [verus-tcb.md](../verus-tcb.md).

______________________________________________________________________

## The obstacle: the `phase` token is trapped in the shared cell

The SM already has the right machinery — `publish` does `deposit authority += Some(p)`, `take` does `withdraw authority -= Some(p)`
(`verified_rt/authority_protocol.rs:108,121`). It is bypassed for a structural
reason, not an incidental one:

- `phase` is `#[sharding(variable)]` — **exactly one** token exists.
- `publish` needs `&mut phase` (Pending→Ready); `take` needs `&mut phase`
  (Ready→Taken).
- That single token lives **inside** `AuthorityCell.ai`, and the cell is
  `Arc`-shared between the publishing task (`verified_rt/task.rs:276`) and the
  taking task (`verified_rt/task.rs:524`) on different threads. Neither thread can
  obtain `&mut` to it.

The act of moving authority from publisher to taker **is** the act of moving that
`phase` token across the thread boundary. `assume_new()` exists precisely because
nothing carries it across. To wire the real permit we must give the token a
carrier.

______________________________________________________________________

## The `ai` term: dissolve it, evict `phase`

`ai: Tracked<AuthorityInstance>` currently bundles two things with **opposite
mobility requirements**:

```rust
pub tracked struct AuthorityInstance {
    tracked inst:  AuthorityProtocol::Instance,  // duplicable, shareable, constant
    tracked phase: AuthorityProtocol::phase,     // linear, must MOVE thread → thread
}
```

- **`inst`** — the `Instance` handle is *duplicable* (`Clone` in proof) and
  constant. It is read only through `slot()` / `auth_id()` / `id()`. It **stays in
  the cell** so the `Arc`-shared cell keeps answering spec queries. `Instance::publish`
  / `Instance::take` take `&self`, so the cell can drive transitions from
  `&self`.
- **`phase`** — the authority baton. There is exactly one. It is **evicted from the
  cell** and becomes a first-class flowing token:
  `new()` → publishing task → flipped Ready by `publish` → shipped across threads by
  the channel → consumed by `take` on the taking task.

So Option B = **dissolve `AuthorityInstance`, keep bare `inst` in the cell, make
`phase` a routed token whose carrier is `GhostOneShot<phase>`.** The `phase` token
is exactly the thing whose consequences `assume_new()` is currently faking.

______________________________________________________________________

## Phased plan

### Phase 1 — One-shot ghost channel primitive

**File:** `verified_rt/signal.rs`

Generalize `TrustedNotify` into a one-shot channel carrying a tracked payload with
a fixed predicate. `external_body`, Mutex+Condvar underneath:

```rust
struct GhostOneShot<G> { /* signal + tracked slot */ }
impl<G> GhostOneShot<G> {
    closed spec fn pred(&self, g: G) -> bool;          // fixed at construction
    fn send(&self, Tracked(g): Tracked<G>) requires self.pred(g);
    fn wait(&self) -> (r: Tracked<G>)       ensures  self.pred(r@);
}
```

Here `G = AuthorityProtocol::phase` and
`pred(p) := p.instance_id() == inst.id() && p.value() is Ready`.

**Gate:** module compiles under `scripts/verus-check.sh`; `pred` plumbing
typechecks. Keep the plain `TrustedNotify` if other call sites still need the
payload-free signal, or make `GhostOneShot<()>` the degenerate case.

### Phase 2 — Split the `ai` term in the protocol layer

**File:** `verified_rt/authority_protocol.rs`

- Drop `AuthorityInstance`'s `phase` field (or keep a thin "genesis" struct used
  only inside `new`). The cell will store a bare `Tracked<Instance>`.

- Expose proof wrappers that take the `phase` token **as an argument** (not
  `&mut self`), forwarding to the generated transition methods:

  ```rust
  proof fn do_publish(tracked inst: &Instance, tracked phase: &mut phase,
                      tracked cap: publish_cap, tracked permit: WritePermit)
      requires old(phase).value() is Pending, /* cap/permit match inst */
      ensures  phase.value() is Ready;

  proof fn do_take(tracked inst: &Instance, tracked phase: phase,
                   tracked cap: take_cap) -> (tracked permit: WritePermit)
      requires phase.value() is Ready, /* cap matches inst */
      ensures  permit.wf() && permit.obj == inst.slot().0
            && permit.version() == inst.slot().1 && permit.auth_id == inst.auth_id();
  ```

  (`do_take`'s ensures comes straight from `wf_authority_content`,
  `verified_rt/authority_protocol.rs:148`.)

**Gate:** SM inductive proofs still close (they are untouched); the two wrappers
verify.

### Phase 3 — Rewire the cell (delete `assume_new`)

**File:** `verified_rt/authority_cell.rs`

- Fields: `signal: TrustedNotify` → `chan: GhostOneShot<phase>`;
  `ai: Tracked<AuthorityInstance>` → `inst: Tracked<Instance>`. Spec fns
  (`inst_id`/`slot`/`auth_id`) read `self.inst@`.

- `publish_permit` — **no longer `external_body`**; gains a `phase` arg:

  ```rust
  pub fn publish_permit(&self, Tracked(cap), Tracked(phase), Tracked(permit)) {
      proof { do_publish(self.inst.borrow(), &mut phase, cap, permit); } // real deposit
      self.chan.send(Tracked(phase));                                     // baton → taker
  }
  ```

- `wait_and_take` — body becomes:

  ```rust
  let Tracked(phase) = self.chan.wait();                       // pred ⇒ phase is Ready
  Tracked(do_take(self.inst.borrow(), phase, take_cap))        // real withdraw
  ```

  Its postconditions (`wf`, slot, version, `auth_id`) are now **proven**; delete
  `assume_new()`.

**Gate:** `authority_cell.rs` verifies with no `external_body` on `wait_and_take`
and no `assume_new`. The only `external_body` left in the handoff path is
`GhostOneShot::{send,wait}` in `signal.rs`.

### Phase 4 — Route the `phase` token to the publisher (the plumbing tax)

**Files:** `verified_rt/vdc/vdc_exec.rs`, `verified_rt/task.rs`,
`verified_rt/state.rs`

The `phase` token must travel with the cell's `publish_cap` (same producer, same
consumer).

- Cell creation (`vdc_exec.rs:304–335`): `new()` now yields
  `(cell, publish_cap, phase, take_cap)`. Put `phase` into the **same** bundle that
  already carries `next_publish_caps` (`VerifiedRtExecHandleBundle`,
  `verified_rt/vdc/vdc_exec.rs:84`). See [open decision](#open-decision) for
  whether it rides the existing seq or gets its own.
- Publisher loop (`task.rs:276`): call
  `publish_permit(Tracked(cap), Tracked(phase), Tracked(permit))`; pop `phase`
  alongside `cap` in the existing reverse-iteration loop. Extend the loop invariant
  with `phase[j].instance_id() == cells@[j].inst_id() && phase[j].value() is Pending`.
- Taker loop (`task.rs:524`): signature unchanged — `phase` arrives via the
  channel, not the bundle.
- `pre_publish_initial` (`vdc_exec.rs:385`): becomes a **real** publish of the
  genesis permit + `chan.send`. The initial `WritePermit` for `INITIAL_VERSION` is
  minted at genesis — that stays a trust point (genesis authority), **separate**
  from the handoff trust this plan closes.

**Gate:** `cargo test` (25 tests) green; full `scripts/verus-check.sh` at 0 errors.

### Phase 5 — Mirror shim + docs

**Files:** `tests/verified_rt_integration.rs`, module headers, `MEMORY.md`

- Update the untrusted mirror (`AuthorityCell` / `publish_permit`,
  `tests/verified_rt_integration.rs:64–79`) to the new signature.
- Rewrite the trust-surface tables in the `authority_cell.rs` /
  `authority_protocol.rs` headers.
- Update `MEMORY.md`: `external_body` count, and the active-design pointer.

______________________________________________________________________

## Trust surface delta

| | before | after Option B |
|---|---|---|
| `wait_and_take` | `external_body` + `assume_new()` **fabricates** the permit; all 4 postconditions assumed | verified; permit comes from SM `withdraw`, fields proven by `wf_authority_content` |
| SM `publish`/`take` | dead code; phase frozen at `Pending`; storage always `None` | live; phase walks Pending→Ready→Taken; storage actually holds the permit |
| residual handoff trust | "a well-formed `WritePermit` materializes from nothing" | "`GhostOneShot` relays one `phase` token, unchanged, exactly once" |
| genesis trust | (unchanged) | (unchanged) initial-version permit minted at init |

**Honest caveat.** `GhostOneShot::wait` is still `external_body` with a
proof-predicate postcondition — exactly the "trusted semantic adapter" that
`MEMORY.md` / [verus-tcb.md](../verus-tcb.md) says to avoid. Option B *shrinks and
isolates* the trust (one reusable channel contract instead of per-cell
fabrication; all permit **content** becomes proven) but does **not** make it
liveness-only.

**Correction to the "before" column (see [Refinement](#refinement-2026-06-04-why-this-is-mandatory-not-just-nicer)).**
The framing "shrinks trust" undersells what changes. `assume_new()` does not just
*assume* the permit's fields — it fabricates a `WritePermit` whose version is
**unanchored to any real commit**, and `commit_effect_ghost` then advances `ObjVersionInner.auth`
from that fabricated fragment. So today the per-object authority is itself faked at
every handoff: there is no sound non-empty instantiation of
`theorem_runtime_refines_sequential` (only `write_count == 0`, per
`head-binding-retrofit-progress.md`). Option B does not *shrink* an existing sound
trust boundary — it **removes an unsoundness** and replaces it with a
liveness-flavored trusted channel. That is a strictly larger upgrade than "shrink".

______________________________________________________________________

## Relationship to Option A

Option A replaces the opaque notify with a **verified lock** (`vstd::rwlock`-style)
whose invariant owns the permit, plus a plain condvar used **only** for parking. In
A the trusted condvar can be wrong (spurious or missed wakeup) and **safety still
holds** — worst case is a hang, never a bad permit. That is the property B does not
reach: B's channel is on the safety path.

Recommendation: do B to make the SM real and delete `assume_new()` now; revisit A
if/when the requirement is "the trusted component cannot break safety, only
liveness." B is forward-compatible with A — the cell API (`publish_permit` taking
`phase`, `wait_and_take` returning a real withdraw) is unchanged; only the carrier
behind it swaps.

______________________________________________________________________

## Downstream payoff

Once `take` is a reachable verified withdraw, the terminal-permit harvest in
[harvest-wiring-plan.md](harvest-wiring-plan.md) becomes literally true: the
stranded terminal `take_cap` (`vdc_exec.rs`, never registered as a "prior") can run
a real `do_take` to extract the last writer's `WritePermit` into the dispatcher,
closing the "terminal permits assumed" gap in
`theorem_runtime_refines_sequential`. Option B is the prerequisite that unfreezes
that path.

______________________________________________________________________

## Open decision

**Does `phase` ride the existing `next_publish_caps` seq, or get its own seq?**
This shapes Phases 2–4. Riding the existing seq means one fewer `Vec`/`Seq` and one
shared loop invariant, but couples two tokens with the same lifetime in one
container (fine — they are produced and consumed together). A separate seq is
cleaner to reason about but adds a parallel tracked `Seq<phase>` and a second
`tracked_pop` per loop step. Default: **ride the existing seq** unless the loop
invariant becomes unwieldy.

______________________________________________________________________

## Refinement (2026-06-04): why this is mandatory, not just nicer

This section was added after auditing `frac.rs`, `concurrent_ghost.rs:15-50`,
`concurrent_boundary.rs:41-102`, and `state.rs:32-63`. It records *why* Option B is
the right shape, corrects a tempting shortcut, and pins the one premise that
survives it.

### The version authority is faked **today**, so there is nothing to read in place

A natural "lighter" instinct is: the authoritative version already lives in
`ObjVersionInner.auth` (`concurrent_ghost.rs:16`), and `commit_effect_ghost` advances it via
`inner.auth.update(...)` (`concurrent_boundary.rs:62`); `lemma_permits_agree_on_authority`
(`concurrent_boundary.rs:80`) already reads it by `agree` with **no** withdrawal. So
why transport anything — just open the invariant at quiescence and read `auth`.

This does not work, for a structural reason:

- The permit `commit_effect_ghost` consumes comes from `wait_and_take` → `assume_new()` — a
  **fabricated** `WritePermit` with an unanchored version.
- `frac::agree` (`frac.rs:381`) will prove `auth == fragment.value` for *any*
  fragment with a matching id, and `frac::update` (`frac.rs:391`) takes
  `&mut GhostVar`. So a fabricated fragment doesn't merely fail to help — it
  **overwrites** the proof's knowledge of `auth` at the first handoff. `auth` is
  corrupted by the fake on every `commit_effect_ghost`.

So in the current architecture **there is no real version anywhere to read** —
not in the traveling permit, not in the invariant. The "read it in place" shortcut
presumes a soundness that does not yet exist. It only becomes valid *after* the
chain is real end-to-end — at which point you already hold the real terminal permit
and the in-place read buys nothing.

### The line-25 `MEMORY` shortcut (commit-count `k`) is **unsound** here — do not retry

`project_version_refinement_plan` line 25 proposes: strengthen `ObjVersionPred` to
carry a ghost commit-count `k` with `auth@.value == INITIAL + k`, increment `k` in
`commit_effect_ghost`'s open block, harvest = one `agree` per `ObjInvariant` (no withdrawal,
sidesteps B1/B2). **This is unsound in the faked architecture.** The increment is
gated on the permit's authority to be in `commit_effect_ghost` at all, and that authority is
fabricated by `assume_new`. `k` would count *faked* commits. Like the in-place read,
it only becomes sound once the handoff is real — and then it is redundant. Record
this so a future session does not burn a cycle on it.

`frac` makes the trap precise: `update` needs `&mut GhostVar`, so the read-witness
is **tied to the updater**. There is no independent dispatcher-held witness; the
only real witness is the single traveling fragment, which dies at `join` (B2).
Giving that fragment a real cross-thread carrier **is** the problem, and Option B
(or the heavier GSM token) is the only thing that supplies one.

### Consequence: Option B's full scope is load-bearing

Because the fake corrupts `auth` at *every* handoff, you cannot keep inter-task
handoff trusted and still harvest a sound terminal version — the terminal fragment
is produced by the last task's `commit_effect_ghost` from the fragment it received, so the
**whole chain from genesis must be real**. Two implications for the plan above:

- **Phase 4's `pre_publish_initial` genesis publish is the root of soundness, not
  incidental plumbing.** The real chain has to start at genesis or it isn't real
  anywhere. Treat it as a first-class verification target, not a tail cleanup.
- **The terminal hop is to the *dispatcher*, not another worker.** Once the chain is
  real, the dispatcher harvests by holding each terminal cell's `take_cap` + `Instance`
  and running `do_take` on the `phase` the terminal writer ships through
  `GhostOneShot`. This is the concrete shape of B3 ("no harvest site") — a
  dispatcher-side `wait`+`do_take` loop over written objects. You do **not** need a
  second mechanism: `lemma_permits_agree_on_authority` would also read the version,
  but it still needs one real witness at the dispatcher, which is exactly what the
  terminal `do_take` produces — so it collapses to the same carry.

### The one premise that survives Option B (shared by every approach)

After the chain is real, `permit.version() == INITIAL + write_count(obj, log)`
reduces to: *the number of real `commit_effect_ghost` calls on `obj` equals
`write_count(obj, log)`* — the sequential VDC accounting
(`chain_length(obj) == write_count(obj, log)`, still `[UNVERIFIED]`, needs the
`vdc_model.rs` audit). This is the residual `theorem_runtime_refines_sequential`
premise (`state.rs:75-83`) and it is **not** closed by any handoff mechanism —
Option B, GSM, or otherwise. De-risk it first; if it fails, every downstream plan
needs one labeled bridge for it.

### Net recommendation (revised)

1. **Option B's core — make `publish`/`take` real from genesis — is mandatory** for
   any sound non-empty instantiation of the theorem. It is not "the wrong tool"; the
   lighter alternatives are unsound without it.
1. **Audit the VDC count fact first** (`vdc_model.rs`). It gates the payoff of *all*
   handoff work; cheapest to falsify.
1. **GSM vs. Option B is the real fork**, and it is a *trust-flavor tie*: both bottom
   out at `TrustedNotify`/`GhostOneShot` ordering for the cross-thread transfer;
   neither is liveness-only. GSM (`tokenized-gsm-plan.md`) is more churn but a cleaner
   end-state (the held token's value **is** the head, generated; deletes
   `GhostVarAuth`/`AtomicInvariant`). Option B is the smaller diff to a sound result
   and is forward-compatible. Pick GSM only if you are already paying to rework the
   version machinery; otherwise Option B.
1. **Option A** remains the only path to liveness-only trust and is orthogonal to the
   above; revisit when "trusted component cannot break safety" becomes a requirement.
