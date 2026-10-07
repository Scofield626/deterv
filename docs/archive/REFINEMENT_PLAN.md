# DeterV End-to-End Refinement Plan (modeled on verified-node-replication)

> Historical design or plan.
> See the [design book](../design.md) and [current trust boundary](../verus-tcb.md) for the current design and proof scope.

> Historical plan. The current `TrustedVdcState::finish` theorem derives the log/count
> correspondence from exclusive dispatcher history and successful completion
> evidence. The old residual-premise ledger below is superseded by
> [current runtime refinement](../../README.md#layer-2-runtime-refinement-machine-checked) and the dispatcher implementation.

**Status:** implemented — the chain below is mechanized up to one explicit,
isolated premise (the runtime↔log correspondence). See
[Implementation outcome](#implementation-outcome).
**Date:** 2026-06-03 (plan); 2026-06-04 (outcome appended)
**Scope:** restructure DeterV's global-refinement proof so that
"concurrent runtime ⇒ `sequential_execution(log)`" is *mechanized*, following
NR's end-to-end *composed* refinement methodology.

Every claim below is grounded in `file:line`. Items I could not verify are
flagged explicitly with **[UNVERIFIED]**.

The forward-looking plan (Steps 1–4, phased implementation, fallback) is kept
below as the design record. What was actually built — and where the plan's
`[UNVERIFIED]` crux landed — is summarized in
[Implementation outcome](#implementation-outcome).

______________________________________________________________________

## Step 1 — NR's methodology (the chain we are modeling)

NR composes three theorems into one end-to-end "impl refines linearizable
spec". The three are stated as trusted, vacuously-bodied `proof fn`s whose
`ensures` is an `implements_*` marker over a trait + a concrete proof witness
(`verified-node-replication/src/lib.rs:66-96`):

| NR theorem | File:line | What it links | Link kind |
|---|---|---|---|
| `theorem_3` | `lib.rs:91-96` | exec `NodeReplicated<DT>` holds/steps `UnboundedLog` tokens | **tokenized SM tokens held by exec** (the `NodeReplicatedT` trait `execute_mut`/`execute` consume/produce `UnboundedLog::local_updates`/`local_reads` tickets — `lib.rs:270-315`) |
| `theorem_2` | `lib.rs:79-87` | `UnboundedLog` (tokenized global SM) **refines** `SimpleLog` (plain labeled SM) | **single-state abstraction function** `interp` (forward simulation) |
| `theorem_1` | `lib.rs:66-74` | `SimpleLog` **refines** `AsynchronousSingleton` (the trusted linearizable spec) | **behavioral / trace refinement** with future-dependent linearization points |

**The intermediate impoverished SM — `SimpleLog`** (`src/spec/simple_log.rs:64`)
is a `state_machine!` (plain, not tokenized) with fields `log: Seq<WriteOp>`,
`version: LogIdx`, `readonly_reqs`, `update_reqs`, `update_resps`, and
*labeled* transitions (`Label<DT> = AsyncLabel<DT>`, i.e. `Internal` /
`Start(rid,input)` / `End(rid,output)`). The data-structure state at any point
is *derived* by folding the log up to `version`
(`compute_nrstate_at_version`, `simple_log.rs:323-339`). It stores no live data
structure — it is the "reference log" analogue.

**theorem_2's link — `interp` (single-state abstraction function).**
`src/spec/unbounded_log_refines_simplelog.rs:51-66` implements the
`UnboundedLogRefinesSimpleLog` trait (declared `lib.rs:439-512`). The shape is
the classic forward-simulation kit:

- `interp(s: UnboundedLog::State) -> SimpleLog::State` (the abstraction fn),
- `refinement_init` (init ↦ init), `refinement_next` (every
  `UnboundedLog::next_strong` step maps to a `SimpleLog::next` step under the
  same label — `lib.rs:469-476`), `refinement_inv`, plus `refinement_add_ticket`
  / `refinement_consume_stub` for the `Start`/`End` boundary labels.
  This is a **per-step, single-state** simulation: no behavior/trace recursion.

**theorem_1's link — `exists_equiv_behavior` (behavioral/trace refinement).**
`src/spec/linearization.rs:38-47` implements
`SimpleLogRefinesAsynchronousSingleton::exists_equiv_behavior(a) -> b` with
`a.wf() ==> b.wf() && behavior_equiv(a,b)`. `behavior_equiv`
(`lib.rs:674-699`) is bisimulation-up-to-stutter over two *behaviors* (cons-list
traces: `SimpleLogBehavior`/`AsynchronousSingletonBehavior`, `lib.rs:611-671`).
The real work is `exists_equiv_behavior_rec(a, r_points)`
(`linearization.rs:50-181`): it recurses **backward over the behavior** carrying
`r_points: Map<ReqId, LogIdx>` — a guess of the log index at which each
in-flight *read* will linearize. Reads in NR have a **future-dependent
linearization point**: a read may be answered at any version in
`[version_when_dispatched, current_version]` (`simple_log.rs:178-191`), so the
point is only known once you see the rest of the trace. `r_points` +
`update_incr_version_refines` (`linearization.rs:669-709`) replay the singleton
to choose those points. This is the heavy machinery.

**How the loop is closed in code.** The three `implements_*` markers are
witnessed by concrete types: `RefinementProof` (linearization, `linearization.rs:35`),
`RefinementProof<DT>` (`unbounded_log_refines_simplelog.rs:45-49`), and the exec
`NodeReplicated<DT>` itself (`lib.rs:94`). Because each theorem is `ensures implements_X::<DT, Witness>()` and Verus type-checks the witness against the
trait, *type-checking the three theorems is the composition*. There is no
single fused `proof fn`; the chain is closed by the fact that the exec API
(`NodeReplicatedT::execute_mut`, `lib.rs:270-291`) is stated in terms of
`UnboundedLog` tokens, which theorem_2 refines to `SimpleLog`, which theorem_1
refines to the trusted `AsynchronousSingleton`.

**Net NR chain:**
`exec (UnboundedLog tokens) —[theorem_3, tokens]→ UnboundedLog SM  —[theorem_2, interp / forward sim]→ SimpleLog SM  —[theorem_1, behavior_equiv / trace refinement w/ r_points]→ AsynchronousSingleton (spec).`

______________________________________________________________________

## Step 2 — Audit of DeterV's current proof (findings confirmed/corrected)

Files read: `framework/{refinement,types,sequential_model,boundary,concurrent_ghost,concurrent_boundary,concurrent_refinement,store}.rs`,
`verified_rt/{authority_protocol,authority_cell,state,task}.rs`,
`verified_rt/vdc/vdc_exec.rs`.

### Bottom layer is real and mechanized — CONFIRMED

- `commit_effect_ghost` (`framework/concurrent_boundary.rs:39-64`) allocates an
  invariant-open credit and, inside `open_atomic_invariant_in_proof!`, does
  `inner.auth.agree(&ghost_var)` then
  `inner.auth.update(&mut ghost_var, ghost_var@.next_spec())` — a genuine
  `GhostVarAuth`/`GhostVar` agree+update on a per-object `AtomicInvariant`
  (`ObjInvariant = AtomicInvariant<(ObjId,int), ObjVersionInner, ObjVersionPred>`,
  `framework/concurrent_ghost.rs:30`; predicate `concurrent_ghost.rs:22-27`).
- `AuthorityProtocol` (`verified_rt/authority_protocol.rs:49-189`) is a fully
  inductive `tokenized_state_machine!` for one-shot `Pending→Ready→Taken`
  permit handoff: `publish` deposits `authority` and consumes `publish_cap`
  (lines 97-110); `take` withdraws `authority` and consumes `take_cap`
  (116-123); all four invariants + inductive proofs close (130-188).
- `WritePermitList::wf` enforces per-object fragment exclusivity ("each object
  at most once") — `concurrent_ghost.rs:86-92` (the `i<j ==> obj_i != obj_j`
  clause at line 89-91).
- `commit_effects` (`concurrent_boundary.rs:247-274`) = trusted
  `store.apply` (272) then the ghost batch advance
  `advance_permits` (273); it is the **sole** exec commit API
  and is actually called from the worker path at `verified_rt/task.rs:628`.

### `DepState`/`head` is spec-only, never a stepped instance — CONFIRMED

- `DepState` is a `tracked struct` (`framework/types.rs:101-104`) but is only
  ever *constructed as a spec value* inside `refinement.rs`
  (`trace_to_dep_state`, `refinement.rs:177-179`) and passed as an argument to
  the theorems. **It is never bound to the live authorities, and there is no
  `state_machine!`/`tokenized_state_machine!` whose state is `DepState` and
  whose steps are `advance_head`.** `head` appears only via `advance_head`
  (`boundary.rs:27-37`) and the `abstraction` projection (`refinement.rs:25-27`).

### `abstraction == sequential_execution` is verified but hypothetical — CONFIRMED

- `theorem_deterministic_execution` (`refinement.rs:126-137`) proves
  `abstraction(dep_state) == sequential_execution(log)` **but takes as
  hypotheses** `dep_state.completed_tasks == log_task_ids(log)` and
  `forall obj. per_object_version_correct(dep_state, log, obj)`
  (`refinement.rs:128-132`). Neither hypothesis is discharged from a run.

### The two halves exist but are NOT chained — CONFIRMED (with a sharpening)

- **L1** = `lemma_advance_write_permits_refines_head`
  (`framework/concurrent_refinement.rs:21-60`): advancing each write permit once
  equals one `advance_head(permits.versions(), permits.objs())`. **It has zero
  call sites** anywhere (grep: only its own definition).
- **L2** = `lemma_inductive_n_tasks` (`refinement.rs:367-384`) via
  `lemma_trace_matches_prefix` (`refinement.rs:299-356`). **Sharpening of the
  original finding:** L2 is actually *stronger* than "L2 iterates advance_head".
  Given a `valid_execution_trace(trace, log)` (`refinement.rs:158-167`) plus
  `trace_no_overflow`, `lemma_inductive_n_tasks` **discharges
  `per_object_version_correct` for the final trace entry** for arbitrary N.
  So L2 already closes the gap between the theorem's hypothesis and a
  `valid_execution_trace`. What is missing is *producing the
  `valid_execution_trace` from the actual run*.
- L1 and L2 are not composed: nothing applies L1 to turn a sequence of
  `commit_effects` batches into the `advance_head` steps that
  `valid_execution_trace` requires, and `valid_execution_trace` is never
  instantiated outside lemma hypotheses (grep confirms only `refinement.rs`).

### Is `valid_execution_trace` ever produced from a real run? — NO (CONFIRMED)

Only referenced inside `refinement.rs` as a predicate / lemma hypothesis. No
constructor, no exec/proof site that builds a `Seq<TraceEntry>` from authorities.

### assume / admit / external_body / assume_specification on the path

(Historical inventory, not the current trust boundary.
`as_read_only` has since been removed, and `StoreWitness` now checks the local apply-call connection.
Writes to shared store state remain trusted.
See [verus-tcb.md](../verus-tcb.md) for current items.)

| Marker | Location | On the version-refinement path? |
|---|---|---|
| `store.apply` `external_body` | `framework/store.rs:80-83` (also `StoreHandle` struct/new/as_read_only/read 53-95) | **Yes** — value apply is invisible to proof (separate value-refinement gap; see notes) |
| `commit_effects` calls trusted `store.apply` | `concurrent_boundary.rs:272` | Yes (only the value side; the ghost side 273 is verified) |
| `AuthorityCell::publish_permit` `external_body` | `verified_rt/authority_cell.rs:90-104` | **Yes** — ghost permit handoff is trusted here |
| `AuthorityCell::wait_and_take` `external_body` + `Tracked::assume_new()` | `authority_cell.rs:115-128` | **Yes** — fabricates the taken `WritePermit` (trust = `TrustedNotify` ordering) |
| `TrustedVdc::pre_publish_initial_cells` `external_body` + `Tracked::assume_new()` | `verified_rt/vdc/vdc_exec.rs:367-401` (assume_new 391) | **Yes** — seeds the initial `(obj, INITIAL_VERSION)` permits |
| `TrustedNotify` (`new/notify_one/wait`) `external_body` | `verified_rt/signal.rs:23-47` | Indirect (substrate under the cells) |
| `TrustedPool` / `PoolHandle` `external_body` + `assume_specification` | `verified_rt/pool.rs:37-69` | Indirect (worker scheduling) |
| `TrustedVdc` map ops `external_body` | `vdc_exec.rs:61,96,143,216,514` | Indirect (DashMap) |

No `assume(...)`/`admit()` inside proof bodies on the path. The trust is
concentrated at the `external_body` boundaries above (consistent with
`docs/verus-tcb.md` and the project memory's "21 external_body, 2 external,
3 assume_specification" count).

______________________________________________________________________

## Step 3 — NR ↔ DeterV map and the gap

| NR artifact | File:line | DeterV counterpart | File:line | Notes |
|---|---|---|---|---|
| Trusted top spec `AsynchronousSingleton` | `lib.rs:547-608` | `sequential_execution(log)` / `ExecutionState` | `sequential_model.rs:35-131` | DeterV's "linearizable spec" is the pure sequential fold — *not* a state machine |
| Intermediate `SimpleLog` SM (plain, labeled) | `simple_log.rs:64` | `head: Map<ObjId,SeqNum>` evolved by `advance_head` + `DepState` projection | `boundary.rs:27-37`, `types.rs:101-104`, `refinement.rs:25-27` | DeterV's intermediate plays SimpleLog's *role* but is a **spec fn / projection, not a stepped instance** |
| Global protocol SM `UnboundedLog` (tokenized) whose behavior is refined | `src/spec/unbounded_log.rs` (referenced `lib.rs:247`) | **none** | — | **DeterV has no stepped global protocol SM.** |
| Guard/transport protocols `CyclicBuffer`, `FlatCombiner` (tokenized) | `src/spec/{cyclicbuffer,flat_combiner}.rs` | `AuthorityProtocol` (tokenized one-shot handoff) | `authority_protocol.rs:49-189` | **Correct alignment:** `AuthorityProtocol` ↔ NR *guard* protocols, **not** `UnboundedLog`. It guards permit handoff; it is not the global linearization SM. |
| `interp` + `refinement_next` (forward sim) | `unbounded_log_refines_simplelog.rs:51-66` | **L1** `lemma_advance_write_permits_refines_head` | `concurrent_refinement.rs:21-60` | L1 is the per-batch "one task's commits = one `advance_head`" step — the analogue of `interp`/`refinement_next`'s *step* obligation, but only for the version map |
| `exists_equiv_behavior` / `behavior_equiv` / `r_points` (trace refinement) | `linearization.rs:50-181`, `lib.rs:674-699` | **L2** `lemma_inductive_n_tasks` / `lemma_trace_matches_prefix` | `refinement.rs:299-384` | DeterV's "iterate the step along the log" — but **with no `behavior_equiv` and no `r_points`** |
| `implements_*` composition by trait+witness type-check | `lib.rs:66-96` | **none** (no top theorem that takes only runtime facts) | — | `theorem_deterministic_execution` still has undischarged hypotheses |

### Why DeterV needs NO `behavior_equiv` / linearization-point recursion — CONFIRMED

NR needs `r_points` because read operations have a **future-dependent
linearization point** (a read can be answered at any version between dispatch
and the current tail, `simple_log.rs:178-191`); the choice is only resolvable by
looking at the rest of the behavior, hence the backward recursion in
`exists_equiv_behavior_rec` (`linearization.rs:50-181`).

DeterV has **no such freedom**: the serialization order is *fixed a priori by
the input log* (`Seq<Transaction>`, `sequential_model.rs:26-29`). The committed
version of an object is a *deterministic function of how many log transactions
wrote it* — there is no in-flight read whose linearization point floats, and no
choice of where an update lands. Equivalently: writes to **distinct** objects
commute (`advance_head` is per-object pointwise, `boundary.rs:27-37`), and
writes to the **same** object are forced into version order by the one-shot
handoff (see crux below). Therefore the "behavior" collapses to a single
canonical order (the log), and DeterV needs only a *forward, per-prefix* step
lemma (L2, already written) — **no bisimulation, no `r_points`, no
`behavior_equiv`.** This plan deliberately introduces none of that machinery.

### The gap, in one paragraph

DeterV has a real mechanized bottom (per-object `GhostVarAuth` increments under
`AtomicInvariant` via `commit_effect_ghost`, serialized by the inductive
`AuthorityProtocol` tokenized SM and `WritePermitList::wf` exclusivity) and a
real mechanized top half (L2: any `valid_execution_trace` of a well-formed log
yields `per_object_version_correct`, hence `abstraction == sequential_execution`
via `theorem_deterministic_execution`). **What is missing is the connective
tissue between them:** (a) nothing aggregates the per-object `commit_effect_ghost`
increments of a single task into the one `advance_head` step that L1 describes
*at a call site* (L1 is unused), and (b) nothing constructs a
`valid_execution_trace` — or, more directly, a final `DepState` whose `head[obj]`
equals the live authority's committed version for every object — from the actual
run, so the hypotheses of `theorem_deterministic_execution` are never discharged
from runtime facts. Closing the gap = producing, from the runtime, a
`DepState`/trace that satisfies L2's premises, then chaining L1∘L2 into a
top-level theorem with no undischarged hypotheses.

______________________________________________________________________

## Step 4 — The plan

### Decision 4.1 — Stepped intermediate SM, or connective lemmas? **→ Connective lemmas.**

**Recommendation: do NOT introduce a new global `state_machine!` /
`tokenized_state_machine!` for the version-map/head. Add connective lemmas
that (a) construct the per-prefix `advance_head` steps from the actual commit
sequence and (b) package the live authorities into a final `DepState`.**

Reasons:

1. **DeterV already has the stepped machines it needs, at the right
   granularity.** Per object, the `GhostVarAuth<SeqNum>` inside `ObjInvariant`
   *is* a monotone counter SM, and `AuthorityProtocol` *is* the tokenized
   handoff SM that linearizes commits to that counter. A new global SM would be
   a third state machine that just re-expresses `advance_head` /
   `sequential_step` (`sequential_model.rs:112-117`), which already coincide by
   construction (the sequential model *reuses* `advance_head`,
   `sequential_model.rs:112-116`). NR needed a *distinct* `SimpleLog` because its
   reference spec (`AsynchronousSingleton`) was genuinely different from its
   protocol (`UnboundedLog`); DeterV's reference spec and ghost step are already
   the same `advance_head`, so the abstraction function is the identity-like
   projection `abstraction` (`refinement.rs:25-27`) and a forward-sim SM buys
   nothing.
1. **The hard part is not the intermediate SM; it is harvesting the final ghost
   state from a distributed, permit-passing runtime.** A new SM does not help
   harvest; it adds an obligation (prove the runtime refines the new SM) on top
   of the harvest we must do anyway.
1. **L2 is already the forward-simulation over prefixes.** It only needs its
   premise (`valid_execution_trace` + `trace_no_overflow`) produced. That is a
   lemma-construction task, not an SM-design task.

The remainder of the plan therefore builds **connective lemmas + a harvest
step**, not a new SM.

______________________________________________________________________

### Decision 4.2 — THE CRUX: obtaining `valid_execution_trace` (per-object commit order = version order) without interleaving reasoning

**Mechanism that forces per-object commits into version order (no thread
interleaving needed):**

For a single object `obj`, the runtime maintains a *chain of one-shot cells*,
one `AuthorityCell` per slot `(obj, v)`:

- The chain is seeded at `(obj, INITIAL_VERSION)` by `pre_publish_initial_cells`
  (`vdc_exec.rs:367-401`), which deposits the initial `WritePermit` (version
  `INITIAL_VERSION`).
- A task that writes `obj` must `wait_and_take` the permit from the *current*
  cell (`authority_cell.rs:115-128`), call `commit_effect_ghost` which advances the
  permit's version by exactly one (`concurrent_boundary.rs:48-53`:
  `result@.version() == write_permit.version().next_spec()`), then
  `publish_permit` the successor into cell `(obj, v+1)`
  (`authority_cell.rs:90-104`).
- `AuthorityProtocol`'s one-shot caps make this a *linear chain*: `publish_cap`
  and `take_cap` are each consumable **exactly once** per slot
  (`authority_protocol.rs:97-123`, invariants `wf_publish_phase`/`wf_take_phase`
  130-139). So for each `v`, at most one task takes `(obj,v)` and at most one
  publishes `(obj,v+1)`. The committed versions of `obj` are therefore exactly
  `INITIAL_VERSION, INITIAL_VERSION+1, …` in strictly increasing order, one per
  task that writes `obj`.

**The key move that avoids interleaving reasoning entirely.** Rather than try
to observe a *global* interleaving and prove it is a valid trace, exploit two
order-independence facts that DeterV already has:

- **Cross-object commutativity:** `advance_head` is pointwise per object
  (`boundary.rs:27-37`); the final `head[obj]` depends only on the multiset of
  writes to `obj`, not on the global order. So any global linearization
  consistent with each object's internal order yields the same final `head`.
- **Per-object version = write count:** by the chain argument above, after the
  run `final_head[obj].value == INITIAL_VERSION + (#tasks in log that write obj)`.
  And `sequential_execution(log).get_version(obj)` equals the same count, by
  induction on the log (this is exactly what
  `lemma_sequential_step_get_version`, `sequential_model.rs:153-181`, gives
  step-wise).

**Two routes to phrase the proof obligation. Recommend Route B; keep Route A as
the literal "construct `valid_execution_trace`" option.**

- **Route A (construct the trace = the log itself).** Define a constructor
  `proof fn run_trace(log) -> Seq<TraceEntry>` that simply *folds the log*:
  `trace[0] = (empty, empty)`, `trace[i+1] = (advance_head(trace[i].head, log[i].write_set), trace[i].completed_tasks.insert(log[i].task_id))`. By
  definition this satisfies `valid_execution_trace` (`refinement.rs:158-167`)
  trivially. The *real* obligation is then a single new lemma:
  `final_head_matches_run_trace`: the harvested `final_head` (Decision 4.2
  harvest below) equals `run_trace(log)[log.len()].head`. That lemma is proved
  per object by the write-count argument, using L1 once per task to relate "this
  task's batch of `commit_effect_ghost`s" to "one `advance_head(.. , write_set_i)`".
  Then `lemma_inductive_n_tasks` (`refinement.rs:367`) finishes. **The trace is
  the log; no interleaving is ever named.**

- **Route B (per-object counting; skip the explicit `Seq<TraceEntry>`).**
  Prove directly `per_object_version_correct(final_dep, log, obj)` for all `obj`
  by establishing `final_head[obj] == INITIAL_VERSION + write_count(obj, log)`
  and `sequential_execution(log).get_version(obj) == INITIAL_VERSION + write_count(obj, log)` (the latter by induction reusing
  `lemma_sequential_step_get_version`). Feed the result straight into
  `theorem_deterministic_execution` (`refinement.rs:126`), bypassing
  `valid_execution_trace` entirely. This is the most honest framing because it
  never even pretends to materialize a global step sequence — it matches the
  actual runtime (distributed per-object counters).

  **Recommendation:** implement Route B as the primary path (it most directly
  models the runtime and needs the least scaffolding), but *keep L2 /
  `valid_execution_trace` as the stated specification* and provide the cheap
  Route-A bridge (`run_trace` = fold the log) so the paper can present the
  L1∘L2 chain literally. Both routes share the same hard lemma: **the harvested
  `final_head[obj]` equals the per-object write count.**

**The genuinely new obligation — harvesting the final ghost state, kept
verified (NOT `external_body`).** The harvest must be a *verified ghost
operation*, not a trusted "drain" at shutdown. An `external_body` recovery of
the terminal permits would put trust at precisely the point we are trying to
prove — that the final per-object version equals the authoritative version — so
the "fully mechanized end state" would be illusory (we'd be assuming the crux).
The fix is to **keep the receipts from the start** rather than dig permits out
at the end. Two complementary techniques, both relying only on caps the
dispatcher already holds:

1. **Retain each object's terminal take-capability at allocation (sequential
   bookkeeping).** When the dispatcher builds an object's cell chain it already
   knows, in log order, that object's terminal slot
   `(obj, INITIAL_VERSION + write_count(obj, log))` — the slot no scheduled task
   takes, i.e. the serialization endpoint. Instead of letting that terminal
   `take_cap` float and recovering the permit at shutdown, the dispatcher
   *retains* each object's terminal `take_cap` in `ConcurrentRtState` ghost state
   at allocation time (`state.rs:24`, `vdc_exec.rs:367-401`). Harvest then is
   "the dispatcher withdraws using a cap it already holds" — a *sequential*
   `AuthorityProtocol::take` (verified: transition `authority_protocol.rs:116`,
   `AuthorityInstance::take:247-263`), with **no concurrency obligation and no
   new trusted boundary.** (`wait_and_take` stays `external_body` only for the
   *racing* mid-chain handoffs between worker threads; the terminal withdraw is
   not a race — it happens after `join`, using a cap held since allocation.)

1. **Better still — fold the count into `ObjVersionPred` so the authoritative
   value is provably the consumed-take-cap count.** Strengthen the per-object
   invariant (`concurrent_ghost.rs:22-27`) from the current
   `auth@.value >= INITIAL_VERSION` to also carry a ghost commit-count `k` with
   `auth@.value == INITIAL_VERSION + k`, incremented inside `commit_effect_ghost`'s
   existing open block (`concurrent_boundary.rs:57-61`) in lockstep with the
   `inner.auth.update(...)`. Then the harvest collapses to a **single `agree`
   per object** against an invariant we *already* open in exactly that pattern
   (`concurrent_boundary.rs:59`) — no permit withdrawal at all. The crux lemma
   `final_head[obj] == INITIAL_VERSION + write_count(obj, log)` becomes a
   consequence of (i) the invariant `auth@.value == INITIAL_VERSION + k` and
   (ii) `k == write_count(obj, log)` once every writing task has committed —
   established by `join` + take-cap accounting (each writing task consumes
   exactly one of `obj`'s take-caps, and the chain holds exactly
   `write_count(obj, log)` of them).

**Recommendation:** adopt (2) as the target and (1) as the mechanism that makes
(2)'s `k == write_count` provable; together they keep the harvest entirely
inside verified ghost code. The only facts left to discharge are *sequential*:
cap conservation (caps minted at allocation == caps consumed by tasks + terminal
caps retained) and `chain_length(obj) == write_count(obj, log)` from VDC
allocation. **Neither requires reasoning about thread interleavings, and neither
adds to the TCB.** This is the difference between a real and a fake verification
win.

______________________________________________________________________

### Decision 4.3 — How L1 and L2 compose; the final top-level theorem

**Composition (Route B primary, Route A bridge):**

1. **Per task (L1 application).** When `commit_effects` runs a task's
   batch (`task.rs:628`), `advance_permits`'s postcondition
   already gives "each permit advanced by one" (`concurrent_boundary.rs:79-87`).
   Apply **L1** (`lemma_advance_write_permits_refines_head`,
   `concurrent_refinement.rs:21`) at this site to package that batch as a single
   `advance_head(versions, objs)` — i.e. one `sequential_step` for that
   transaction. *New work:* call L1 here (it currently has no caller) and thread
   the resulting fact into an accumulator (Route A's `run_trace` step, or
   Route B's per-object counter increment).
1. **Across tasks / harvest (the new connective lemma).** Prove
   `final_head[obj] == INITIAL_VERSION + write_count(obj, log)` for all `obj`
   from the per-object chain (Decision 4.2). This is the crux lemma.
1. **L2.** Feed `final_dep` into `theorem_deterministic_execution`
   (`refinement.rs:126`) — its two hypotheses (`completed_tasks == log_task_ids(log)` and `forall obj. per_object_version_correct`) are now
   *facts* from steps 2 and the harvest. (Route A instead routes through
   `lemma_inductive_n_tasks`, `refinement.rs:367`, with `run_trace(log)` as the
   witness trace — identical conclusion.)

**Final top-level theorem (the analogue of NR's composed theorem_1/2/3), with
no undischarged hypotheses:**

```text
// proposed: framework/refinement.rs (or a new framework/top_theorem.rs)
pub proof fn theorem_runtime_refines_sequential<S: CommitStore>(
    // runtime witnesses the dispatcher has held since allocation — no shutdown drain:
    tracked terminal_take_caps: Map<ObjId, AuthorityProtocol::take_cap>, // retained terminal caps
    tracked conc_state:         ConcurrentRtState,                       // the live ObjInvariants
    log: Seq<Transaction>,
)
    requires
        log_well_formed(log),
        all_tasks_joined(log),                       // every writing task has committed
        // the dispatcher retained one terminal cap per written object, and the
        // VDC built exactly write_count(obj,log) slots per object, in log order:
        terminal_caps_wf(terminal_take_caps, conc_state, log),
    ensures
        // harvest is INTERNAL and verified: one `agree` per ObjInvariant (opened as
        // in commit_effect_ghost, concurrent_boundary.rs:59) using the strengthened
        // ObjVersionPred `auth@.value == INITIAL + k`; no permit dug out at shutdown.
        abstraction(harvest_dep_state(terminal_take_caps, conc_state, log))
            == sequential_execution(log),
```

The body: harvest each object's authoritative version by a single `agree`
against its `ObjInvariant` (the strengthened `ObjVersionPred` yields
`head[obj] == INITIAL + k`), prove `k == write_count(obj, log)` from cap
conservation + `terminal_caps_wf`, conclude `per_object_version_correct` for
every object and `completed_tasks == log_task_ids(log)`, then call
`theorem_deterministic_execution`. The point is that **its only premises are
facts about the live runtime (`terminal_take_caps`, `conc_state`) and the input
`log`** — `valid_execution_trace`, `per_object_version_correct`, and `DepState`
no longer appear as *assumed* inputs; they are derived. The `terminal_caps_wf`
predicate is discharged by the dispatcher having *retained* those caps since
allocation (sequential bookkeeping), **not** by any shutdown drain — so no
`external_body` sits between the live authorities and the crux.

______________________________________________________________________

### Phased implementation

Each phase: concrete edits · NR analogue · feasibility/risk.

**Phase 0 — Spec scaffolding for per-object write counts (low risk).**

- *Edits:* add `spec fn write_count(obj, log) -> nat` and
  `proof fn lemma_seq_exec_version_is_write_count(log, obj)` to
  `sequential_model.rs` (induction reusing `lemma_sequential_step_get_version`,
  `sequential_model.rs:153`). Pure spec/proof, no runtime changes.
- *NR analogue:* `compute_nrstate_at_version` lemmas (`simple_log.rs:323`).
- *Risk:* low; standard `Seq` induction (DeterV already has the take/push
  idioms, `refinement.rs:219-290`).

**Phase 1 — Call L1 at the commit site; accumulate per-task step facts (medium).**

- *Edits:* in the worker commit path (`task.rs` around 628-668), after
  `commit_effects`, invoke
  `lemma_advance_write_permits_refines_head` (`concurrent_refinement.rs:21`) to
  obtain the `advance_head` fact for the task's `write_set`. Thread it into a
  ghost accumulator (`Tracked` per-object counter map, or Route-A trace builder).
- *NR analogue:* `refinement_next` discharging one protocol step
  (`unbounded_log_refines_simplelog.rs:64`).
- *Risk:* medium. Requires aligning the task's `write_set` (from `obj_versions@`,
  `task.rs:52`) with `permits.objs()`. The alignment lemmas already exist
  (`task.rs:61-201`), so this is plumbing, not new theory.

**Phase 2 — Verified harvest: counted invariant + retained terminal caps (the
crux; medium-high, but NO new trusted boundary).**

- *Edits:*
  - **Strengthen the per-object invariant.** Add a ghost commit-count to
    `ObjVersionInner`/`ObjVersionPred` (`concurrent_ghost.rs:15-27`) so the
    predicate carries `auth@.value == INITIAL_VERSION + k`; increment `k` inside
    `commit_effect_ghost`'s existing open block (`concurrent_boundary.rs:57-61`) in
    lockstep with `inner.auth.update(...)`.
  - **Retain terminal caps from allocation.** Extend `ConcurrentRtState`
    (`state.rs:24`) with `Tracked<Map<ObjId, AuthorityProtocol::take_cap>>`
    populated at cell-chain allocation (`vdc_exec.rs:367-401` and the
    registration path), holding each object's terminal `take_cap`.
  - **Internal verified harvest.** `proof fn harvest_dep_state(...) -> DepState`:
    per object, one `agree` against `ObjInvariant` opened as in `commit_effect_ghost`
    (`concurrent_boundary.rs:59`), reading `head[obj] == INITIAL + k` directly
    from the strengthened invariant — no permit withdrawal, no `wait_and_take`.
  - **Sequential lemmas:** cap conservation (minted == consumed + retained) and
    `k == write_count(obj, log)` after `join`.
- *NR analogue:* exec reading out `UnboundedLog` tokens (`theorem_3`, `lib.rs:91`)
  — but here it is an invariant `agree`, not a token handoff, and it is verified.
- *Risk:* medium-high, but **no `external_body` drain and no concurrency
  obligation** (the whole point of the receipts-from-start design). Two
  sub-risks, both *sequential*:
  (i) **Threading `k` through the commit loop.** The strengthened invariant must
  pass through every `commit_effect_ghost` caller without breaking
  `advance_permits`'s loop invariant
  (`concurrent_boundary.rs:100-129`) — mechanical, but touches the hot proof.
  (ii) **`chain_length(obj) == write_count(obj, log)`** depends on the VDC
  allocating exactly one slot per (object, writing-task) in log order. That fact
  lives in `vdc/vdc_model.rs` / registration (`task.rs:14-23` imports
  `registered_version_from_view` etc.) — **[UNVERIFIED]** whether the current
  VDC specs already expose it; needs a `vdc/vdc_model.rs` audit. **This is now
  the single genuinely open obligation, and it is sequential.**

**Phase 3 — Crux lemma + top theorem (medium, given Phase 2).**

- *Edits:* `proof fn lemma_final_head_is_write_count` (combines Phase 1
  accumulator + Phase 2 harvest); `theorem_runtime_refines_sequential` (Decision
  4.3); wire `theorem_deterministic_execution` (`refinement.rs:126`).
- *NR analogue:* the `implements_*` composition (`lib.rs:66-96`).
- *Risk:* medium; mostly mechanical once Phases 1-2 land.

**Phase 4 — Optional Route-A bridge for the paper (low).**

- *Edits:* `proof fn run_trace(log) -> Seq<TraceEntry>` (fold the log) +
  `lemma_run_trace_valid` (trivially satisfies `valid_execution_trace`); restate
  the top theorem via `lemma_inductive_n_tasks` (`refinement.rs:367`) so the
  paper can show the literal L1∘L2 chain.
- *Risk:* low; pure spec glue.

______________________________________________________________________

## Honesty ledger

> This ledger is the plan's *projected* end state. For the **actual** mechanized
> state and where it diverged (e.g. no counter field; harvest via a permit-agree
> kernel), see [Implementation outcome](#implementation-outcome).

### End state (all phases complete)

| Claim | Status |
|---|---|
| Per-object version monotone increment under `AtomicInvariant` | **mechanized** (`commit_effect_ghost`, `concurrent_boundary.rs:39`) |
| One-shot permit handoff serializes per-object commits | **mechanized SM** (`AuthorityProtocol`, `authority_protocol.rs`); the exec *use* was trusted `external_body` when this plan was written — **superseded by Option B**: `publish_permit`/`wait_and_take` are now verified (`do_publish`/`do_take`), see `option-b-progress.md` |
| One task's batch = one `advance_head` (L1) | **mechanized** (`concurrent_refinement.rs:21`), now *used* |
| `valid_execution_trace ⇒ per_object_version_correct` (L2) | **mechanized** (`refinement.rs:367`) |
| `auth@.value == INITIAL + commit_count` (strengthened `ObjVersionPred`) | **mechanized** (Phase 2; invariant maintained by `commit_effect_ghost`) |
| Harvest of final per-object version from live authorities | **mechanized** — single `agree` against `ObjInvariant` (`concurrent_boundary.rs:59` pattern) using caps the dispatcher *retained from allocation*; **no `external_body` drain, no concurrency obligation** |
| `final_head[obj] == INITIAL + write_count(obj,log)` (crux) | **mechanized** modulo the one `[UNVERIFIED]` VDC counting fact below |
| VDC `chain_length(obj) == write_count(obj, log)` | **[UNVERIFIED]** — sequential fact, depends on `vdc/vdc_model.rs` specs (Phase 2 risk ii) |
| `runtime ⇒ sequential_execution(log)` with no undischarged hypotheses | **mechanized** modulo the single `[UNVERIFIED]` sequential VDC counting fact (no trusted boundary inserted in the crux) |
| Value-level correctness (the actual stored *values*, not versions) | was out of scope when this plan was written — **partially landed since**: `store.apply` now returns a trusted `StoreWitness` (commit-boundary value coupling) and the spec-level value refinement is verified; runtime carrier still future work. See `docs/value-refinement-design.md` §8 |

### Per milestone

- **After Phase 0-1:** L1 is exercised; per-task `advance_head` facts exist.
  Still *assumed*: the final `DepState` (no harvest yet). Hypotheses of
  `theorem_deterministic_execution` remain undischarged.
- **After Phase 2:** harvest is verified (counted `ObjVersionPred` + `agree`,
  caps retained from allocation); `final_head` is *provably* bound to live
  authorities with **no new trusted boundary**. The only open item is the
  sequential VDC `chain_length == write_count` fact (`[UNVERIFIED]` pending the
  `vdc_model.rs` audit).
- **After Phase 3:** top theorem closes; remaining trust = the *pre-existing*
  TCB only — mid-chain `wait_and_take`/`publish_permit` (`authority_cell.rs:90,115`),
  `TrustedNotify`, store value-apply (`store.rs:80`) — all already in
  `docs/verus-tcb.md`. Crucially, **none of the crux equality is trusted.**

______________________________________________________________________

## Minimal-honest fallback (if Phase 2 is out of scope)

Because the harvest is now verified ghost bookkeeping (counted `ObjVersionPred`

- retained caps + a single `agree`, Decision 4.2 / Phase 2), the crux equality
  is *genuinely* closed — the fallback is **not** "trust the harvest." The only
  item that may resist mechanization is the *sequential* VDC fact
  `chain_length(obj) == write_count(obj, log)` (Phase 2 risk ii). The
  minimal-honest fallback isolates exactly that, and nothing more:

1. **Keep L1 and L2 as mechanized lemmas** (they already are:
   `concurrent_refinement.rs:21`, `refinement.rs:367`) and add Phase 1 so **L1
   is actually called** at the commit site (`task.rs:628`) — cheap, and removes
   the "L1 is dead code" criticism.
1. **Land the verified harvest (Phase 2 invariant + retained caps + `agree`)
   regardless** — it adds no TCB, so there is no honesty reason to skip it. The
   harvest gives `head[obj] == INITIAL + k` as a *theorem*, not an assumption.
1. **If and only if the VDC audit cannot supply `k == write_count`,** isolate
   that one sequential fact behind a single, explicitly-named bridge — and note
   it does **not** touch the concurrent crux:
   ```text
   // TRUSTED BRIDGE (paper-level): the VDC allocates exactly write_count(obj,log)
   // slots per object in log order, so the consumed-take-cap count k equals the
   // log write count. A property of sequential dispatcher bookkeeping — NOT a
   // concurrency or authority-aggregation assumption.
   #[verifier::external_body] // or an `assume` isolated to one proof fn
   pub proof fn assume_chain_length_is_write_count(log, obj)
       ensures chain_length(obj) == write_count(obj, log);
   ```
1. **Paper claim, precisely worded:** "L1 (per-task batch ↦ `advance_head`), L2
   (`valid_execution_trace` ↦ `sequential_execution`), and the harvest of the
   final per-object version from the live authorities (counted invariant +
   retained terminal caps) are all mechanically verified in Verus with no added
   trusted boundary. The composition 'runtime ⇒ `sequential_execution`' is
   closed *modulo at most one explicitly stated, purely sequential assumption* —
   that the dispatcher allocates one slot per object-write in log order — which
   touches only VDC bookkeeping, not the concurrent authority handoff."

This is strictly smaller and more honest than digging permits out at shutdown:
the single residual `assume` (if even needed) is a *sequential* allocation-count
fact, **not** the crux equality — today's gap, by contrast, leaves *both*
hypotheses of `theorem_deterministic_execution` unjustified and L1 unused.

______________________________________________________________________

## Appendix — anchored file:line index

- Abstraction fn `abstraction`: `framework/refinement.rs:25-27`
- Determinism theorem (hypothetical): `framework/refinement.rs:126-137`
- `valid_execution_trace` predicate: `framework/refinement.rs:158-167`
- L2 `lemma_inductive_n_tasks`: `framework/refinement.rs:367-384`;
  `lemma_trace_matches_prefix`: `:299-356`
- L1 `lemma_advance_write_permits_refines_head`: `framework/concurrent_refinement.rs:21-60` (no callers)
- `advance_head`: `framework/boundary.rs:27-37`
- `sequential_execution` / `sequential_step`: `framework/sequential_model.rs:122-131` / `:112-117`
- `lemma_sequential_step_get_version`: `framework/sequential_model.rs:153-181`
- `DepState` (tracked, spec-only): `framework/types.rs:101-104`
- `commit_effect_ghost` (agree+update under invariant): `framework/concurrent_boundary.rs:39-64`
- `commit_effects` (+ trusted `store.apply`): `framework/concurrent_boundary.rs:247-274`; called at `verified_rt/task.rs:628`
- `WritePermitList::wf` (per-object uniqueness): `framework/concurrent_ghost.rs:86-92`
- `AuthorityProtocol` tokenized SM: `verified_rt/authority_protocol.rs:49-189`
- `AuthorityCell` trusted handoff: `verified_rt/authority_cell.rs:90-128`
- `pre_publish_initial_cells`: `verified_rt/vdc/vdc_exec.rs:367-401`
- `ConcurrentRtState` / init: `verified_rt/state.rs:24-166`
- NR theorems 1/2/3: `verified-node-replication/src/lib.rs:66-96`
- NR `SimpleLog` SM: `.../src/spec/simple_log.rs:64`
- NR `interp` / forward sim: `.../src/spec/unbounded_log_refines_simplelog.rs:51-66`
- NR linearization / `r_points` / `behavior_equiv`: `.../src/spec/linearization.rs:50-181`, `.../src/lib.rs:674-699`

______________________________________________________________________

## Implementation outcome

What was actually built (2026-06-04), against the plan above. Verus:
**84 verified, 0 errors**; 25 `cargo test` pass; **TCB unchanged** (no new
`external_body`/`assume_specification`/`external`/`assume`/`admit`).

### Resolution of the `[UNVERIFIED]` crux

The plan's single genuinely-open obligation was the *sequential* fact
`chain_length(obj) == write_count(obj, log)` (Phase 2 risk ii). Audit result:
`Transaction`, `write_count`, `chain_length` appear **nowhere** in
`verified_rt/`. **The runtime materializes no `Seq<Transaction>` log** —
`log: Seq<Transaction>` exists only in `framework/{sequential_model,refinement}.rs`
as a spec artifact. The VDC counts per-object registrations
(`registered_view`, advanced `+1` per registration) but `registered_view` is
`uninterp spec` and is never tied to a `Seq<Transaction>`.

Consequence: "the runtime was driven by exactly the transactions in `log`" is an
**input assumption about the caller**, not a runtime invariant — the spawn/VDC
exec API takes per-task `obj_versions`, with no `Transaction`/`log` threaded
through it. So this fact cannot become a theorem at the current API boundary. It
is therefore carried as an **explicit `requires` premise** (not a new `assume`/
`external_body`, per the no-new-trust rule).

### What is mechanized

| Fact | Location |
|---|---|
| `sequential_execution(log).get_version(obj).value == INITIAL + write_count(log,obj)` | `sequential_model.rs lemma_seq_exec_version_is_write_count` |
| one task's commit batch = one `advance_head` step (L1 now **used**) | `concurrent_refinement.rs lemma_commit_batch_refines_advance_head` |
| verified harvest: the terminal `WritePermit` is the authoritative committed version (single open + `agree`, no drain, no new trust) | `concurrent_boundary.rs lemma_permits_agree_on_authority` |
| version determinism: harvested version == sequential version (needs only the version premise, not reader completion) | `refinement.rs lemma_runtime_version_refines_sequential` |
| full `ExecutionState` equality from the runtime↔log premise + completion | `refinement.rs lemma_runtime_refines_sequential` |
| **top theorem:** harvested runtime state refines `sequential_execution(log)` | `verified_rt/state.rs theorem_runtime_refines_sequential` (moved there when re-anchored on held terminal permits; the framework-level lemmas remain in `refinement.rs`) |

### What the top theorem proves

`theorem_runtime_refines_sequential(terminal_permits, completed_tasks, log)`
ensures

```
abstraction(harvested_dep_state(terminal_permits, completed_tasks))
    == sequential_execution(log)
```

i.e. the `DepState` harvested by reading each object's committed version from the
dispatcher-held terminal `WritePermit` equals, **per object version and per
executed task**, the result of executing `log` sequentially. Object *values* are
out of scope (`store.apply` is `external_body`) — this is version/commit-order
determinism, the honest framing given the trusted store.

**Remaining premises** (all explicit `requires`; none added to the TCB):

1. `log_well_formed(log)` — unique task ids.
1. `completed_tasks == log_task_ids(log)` — reader-inclusive completion (the
   carrier for read-only tasks, which have no write slot / terminal permit; the
   *version-only* lemma does not need it).
1. well-formedness of `sequential_execution(log)` and the harvested abstraction.
1. `INITIAL + write_count(log,obj) <= MAX_VERSION` — no `u64` overflow.
1. **`terminal_permits[obj].version().value == INITIAL + write_count(log,obj)`** —
   the runtime↔log correspondence (the residual above). The harvest discharges
   the `head == permit.version()` half; this premise is the
   `permit.version() == INITIAL + write_count` half.
1. `write_count(log,obj) > 0 ==> terminal_permits.contains_key(obj)` — coverage:
   the dispatcher retains one terminal permit per written object.

### Decisions that diverge from the plan

- **No counter field on `ObjVersionInner`.** The plan proposed a ghost `k` with
  `auth@.value == INITIAL + k`. But `auth@.value` *is* the committed version and
  every `commit_effect_ghost` does exactly `+1`, so `k` is definitionally
  `auth@.value - INITIAL` and adds no content. The real gap is the *harvest*
  (getting the in-invariant version into a durable `DepState`), which is what
  `lemma_permits_agree_on_authority` provides. The authoritative version lives
  inside the `AtomicInvariant` and the open credit is `exec`-only, so the durable
  witness is the held `WritePermit`; the strongest fact that escapes the open is
  "any two permits on one authority agree", which is exactly the kernel.
- **Bridging via the per-object premise, not `valid_execution_trace`.** Route B
  of the plan: the top theorem feeds the harvested versions straight into
  `theorem_deterministic_execution`. `valid_execution_trace`/L2 remain as the
  stated spec; the Route-A `run_trace` bridge (Phase 4) was not needed.

### To fully close premise 5 (future work)

Thread a `Transaction`/`log` through the verified-runtime exec API
(`spawn_task_verified_concurrent` / VDC registration) and prove each task's
registration corresponds to `log[i]` — i.e. give the runtime a *materialized log*
plus a verified `registration-count == write_count` lemma. This is the only
no-new-trust path to making premise 5 a theorem; the counter-field / retained-cap
machinery does not avoid it (it bottoms out on the same missing carrier).

### Files changed

- `framework/sequential_model.rs` — `write_count`, `lemma_write_count_drop_last`,
  `lemma_seq_exec_version_is_write_count`.
- `framework/concurrent_refinement.rs` — `lemma_commit_batch_refines_advance_head`
  (gives the previously-dead L1 a caller).
- `framework/concurrent_boundary.rs` — `lemma_permits_agree_on_authority` (+
  `OpenInvariantCredit` import).
- `framework/refinement.rs` — `head_matches_write_counts`,
  `lemma_runtime_version_refines_sequential`, `lemma_runtime_refines_sequential`,
  `harvested_head`, `harvested_dep_state`, `theorem_runtime_refines_sequential`.

No runtime/exec code changed; no spec or invariant weakened.

## Post-session update (2026-08-09): harvest landed, theorem exercised

The B3 harvest blocker is closed (see `docs/option-b-progress.md`
"B3 close-out"):

- **Harvest is real.** `TrustedVdc::take_terminal_cell` (one new
  `external_body` extraction primitive, registration-class trust: surfaces the
  stored terminal `take_cap`, fabricates nothing) plus the **verified**
  `harvest_terminal_permit` (`verified_rt/task.rs`) populate
  `ConcurrentRtState::terminal_permits` with permits whose
  `wf`/slot/version/`auth_id` are **proven** via `wait_and_take`/`do_take`.
- **The top theorem is instantiated on non-empty data.**
  `verified_rt/direct/e2e.rs::run_refinement_e2e` is a fully verified driver:
  the concrete log `T1:w{x}, T2:w{x,y}, T3:w{y}` runs through the real
  runtime, the driver harvests `x@4, y@4`, then calls
  `theorem_runtime_refines_sequential` with every premise — including
  premise 5, the runtime↔log correspondence — discharged by Verus for this
  concrete log. Runs as smoke case `refinement_e2e`.
- **Premise 5 in general is unchanged**: for arbitrary workloads it remains an
  explicit `requires` with no runtime carrier (the audit above still applies).
  The e2e driver shows the premise is dischargeable, not vacuous.
