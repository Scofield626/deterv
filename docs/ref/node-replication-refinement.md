# How verified-node-replication (NR) Connects Its Refinement Layers

**Scope:** how NR proves "the executable refines the linearizable spec" by stacking
three machines and connecting adjacent layers. NR-only; no DeterV.
**Source:** `~/verified-node-replication/verified-node-replication/src/`. All
claims are anchored to `file:line` as read on 2026-06-04.

______________________________________________________________________

## The stack at a glance

```
exec  NodeReplicated<DT>            ← real running code; HOLDS UnboundedLog ghost tokens
   │   theorem_3 : the exec API is TYPED in terms of UnboundedLog tokens
   ▼
UnboundedLog   (tokenized SM)       ← live, stepped distributed protocol machine
   │   theorem_2 : interp() + refinement_next   (forward simulation via abstraction function)
   ▼
SimpleLog      (plain labeled SM)   ← "reference log" machine (exposes read nondeterminism)
   │   theorem_1 : exists_equiv_behavior / behavior_equiv + r_points  (trace refinement)
   ▼
AsynchronousSingleton  (trusted spec)  ← the linearizable specification
```

The three `theorem_1/2/3` are **trusted, vacuously-bodied** `proof fn`s whose
`ensures` is an `implements_*` marker, each **witnessed by a concrete type**
(`lib.rs:66-96`):

| Theorem | `file:line` | Connects | Mechanism | Witness |
|---|---|---|---|---|
| `theorem_3` | `lib.rs:91-96` | exec ↔ UnboundedLog | exec API consumes/produces UnboundedLog tokens | `NodeReplicated<DT>` |
| `theorem_2` | `lib.rs:79-87` | UnboundedLog ↔ SimpleLog | forward simulation (`interp` + `refinement_next`) | `RefinementProof<DT>` |
| `theorem_1` | `lib.rs:66-74` | SimpleLog ↔ AsynchronousSingleton | trace refinement (`behavior_equiv`, `r_points`) | `RefinementProof` |

There is **no single fused proof**. The chain is closed by *type-checking*: the
exec API is stated in terms of UnboundedLog tokens, which `theorem_2` refines to
SimpleLog, which `theorem_1` refines to the trusted spec. Verus checking that
each witness type implements its trait *is* the composition.

______________________________________________________________________

## Layer 1 — exec ↔ UnboundedLog: binding by ghost tokens (theorem_3)

This is the layer that pins everything else to a real run. The executable does
not merely *describe* protocol steps — its API **consumes and produces the
UnboundedLog tokens themselves**, so it cannot take a step without moving ghost
state of the live SM.

The bottom layer is the `NodeReplicatedT` trait (`lib.rs:270-315`). Its operation
methods take and return `UnboundedLog` tokens directly:

```rust
fn execute_mut(
    &self,
    op:     DT::WriteOperation,
    tkn:    Self::TT,
    ticket: Tracked<UnboundedLog::local_updates<DT>>,        // ← ghost token IN
) -> Result<
        (DT::Response, Self::TT, Tracked<UnboundedLog::local_updates<DT>>),  // ← ghost token OUT
        (Self::TT, Tracked<UnboundedLog::local_updates<DT>>),
     >
    requires  is_update_ticket(ticket@, op, self.unbounded_log_instance())   // token in Init
    ensures   result matches Ok(ok) ==>
                  is_update_stub(ok.2@, ticket@.key(), ok.0, self.unbounded_log_instance());
              // ↑ token in Done, carrying the returned response
```

- **Ticket (input):** `is_update_ticket` (`lib.rs:357-367`) requires the
  `local_updates` token be in state **`Init`** carrying `op`, and tied to the
  log instance id. "This update exists but has no logical effect yet."
- **Stub (output, on `Ok`):** `is_update_stub` (`lib.rs:370-382`) ensures the
  same token is now in state **`Done`** with `Done.ret == ok.0` (the returned
  response). Holding the `Done` token *is* the proof the operation completed and
  that its result is the linearized one.
- **`Err` branch:** returns the ticket **unchanged (still `Init`)**
  (`lib.rs:290`). This is NR explicitly *not* promising progress: a call may not
  complete; the verified guarantee is conditional on `Ok`. (Safety, not liveness:
  completion is a state predicate — "I now hold a `Done` token" — and the path
  toward it is unverified.)

The `local_updates`/`local_reads` tokens are fields of the UnboundedLog
tokenized state machine (the `UpdateState` lifecycle
`Init → Placed → Applied → Done`, `unbounded_log.rs:218-226`; the `ReadonlyState`
lifecycle `Init → VersionUpperBound → ReadyToRead → Done`, `:57-65`). Because the
exec signature is written in these tokens, **the UnboundedLog state is not a free
variable** — it is whatever the tokens the executable holds say it is. That is
the binding `theorem_3` certifies (`implements_NodeReplicated`).

______________________________________________________________________

## Layer 2 — UnboundedLog ↔ SimpleLog: forward simulation via abstraction function (theorem_2)

This is the heart of the question "how do the layers connect?". The connection is
**one total projection function `interp` plus a per-transition commuting-square
proof `refinement_next`** — i.e. a forward simulation whose abstraction *relation*
is the graph of a *function*.

### The two states are very different

**UnboundedLog** (the live protocol): shared log `log: Map<nat, LogEntry>`, global
`tail`, `version_upper_bound`, per-request progress maps `local_reads` /
`local_updates` with detailed phases, plus per-node combiner/replica state.

**SimpleLog** (`simple_log.rs:64`): just `log: Seq<WriteOp>`, a single
`version: LogIdx`, and coarse request maps `readonly_reqs` / `update_reqs` /
`update_resps`. No nodes, no combiner, no replicas. The data-structure value is
*derived* by folding the log up to `version` (`nrstate_at_version`,
`simple_log.rs:323-339`). It is the "reference log" — it stores no live data
structure.

### `interp`: a total, forgetful, field-by-field projection

`interp(s: UnboundedLog::State) -> SimpleLog::State`
(`unbounded_log_refines_simplelog.rs:233-241`) is total on every UnboundedLog
state:

| SimpleLog field | from UnboundedLog | effect |
|---|---|---|
| `log` | `interp_log(s.tail, s.log)` | entries `0..tail` of the shared `Map`, read off as a `Seq` |
| `version` | `s.version_upper_bound` | *is* UnboundedLog's version bound |
| `readonly_reqs` | `interp_readonly_reqs(s.local_reads)` | collapse `Init/VersionUpperBound/ReadyToRead/Done` → `Init` / `Req{op,version}` |
| `update_reqs` | `interp_update_reqs(s.local_updates)` | the updates still in `Init` |
| `update_resps` | `interp_update_resps(s.local_updates)` | updates that left `Init` (`Placed/Applied/Done`), carrying their log index |

`interp` **forgets implementation detail**: replicas, the combiner, and the
distinctions `ReadyToRead` vs `Done` / `Placed` vs `Applied` vs `Done` all
collapse to the same SimpleLog state. That collapsing is what makes the step
proof possible.

### The forward-simulation obligation = a commuting square

The relation is functional: `R(c, a)  ⟺  a == interp(c)`. So forward simulation
collapses to "the square commutes with `interp` on both sides". `refinement_next`
(`unbounded_log_refines_simplelog.rs:271`; trait at `lib.rs:470-477`):

```
refinement_next(pre, post)
  requires  pre.invariant() && post.invariant()
            && UnboundedLog::State::next_strong(pre, post)        // ANY real protocol step
  ensures   SimpleLog::State::next(interp(pre), interp(post), AsyncLabel::Internal)
```

```
   pre  ─── UnboundedLog step ───▶  post
    │                                │
  interp                           interp
    ▼                                ▼
 interp(pre) ── SimpleLog step ───▶ interp(post)
```

A full forward simulation is this square **plus** two more ingredients — the
square alone is only the inductive step:

1. **Base case** — `refinement_init` (`:247-261`): `init ↦ init`.
1. **Restricted to reachable states** — the square is required only when
   `pre.invariant()` holds; `refinement_inv` (`:246`) carries the invariant
   across `interp`. The simulation is proved on the reachable subset only.
1. **Labeled, up to stutter** — external `Start`/`End` labels are preserved
   verbatim; internal steps map to `Internal` or to SimpleLog's `no_op` stutter.
   Preserving external labels is what upgrades reachability to *observable
   behavior inclusion* (refinement).

Verus derives the trace-level inclusion from (base + step-on-reachable +
label-preservation) by induction; the proof author supplies only the square.

### The step proof is a case split — three representative shapes

`case_on_next_strong!` (`:288-430`) splits over every UnboundedLog transition:

**(a) Real step the abstraction sees** — `update_place_ops_in_log_one` (a node
flushes one queued update into the shared log) ↦ SimpleLog `update_add_op_to_log`
(`simple_log.rs:225-235`):

```rust
update_place_ops_in_log_one(node_id, rid) => {
    let op = pre.local_updates.index(rid).get_Init_op();
    assert_seqs_equal!(interp(pre).log.push(op), interp(post).log);   // projected log grew by `op`
    ...
    SimpleLog::show::update_add_op_to_log(interp(pre), interp(post), aop, rid);
}
```

The `assert_seqs_equal!` proves the square commutes for this case; `show::…`
invokes the SimpleLog transition to certify `interp(post)` is reachable from
`interp(pre)`.

**(b) Real step the abstraction forgets** — `readonly_ready_to_read`,
`readonly_apply`, `update_done`, `exec_load_local_version`,
`exec_load_global_head` ↦ SimpleLog **`no_op`** (`simple_log.rs:276`):

```rust
update_done(rid) => {
    assert_maps_equal!(interp(pre).update_resps, interp(post).update_resps);
    assert_maps_equal!(interp(pre).update_reqs,  interp(post).update_reqs);
    SimpleLog::show::no_op(interp(pre), interp(post), aop);
}
```

Most distributed machinery (replicas catching up, applying to a local copy,
marking a local update done) is *invisible* under `interp`, so it is stutter.

**(c) Boundary steps carrying shared labels.** Two transitions cross the API
boundary and carry an `AsyncLabel` that is the **same currency in both machines**:

- `refinement_add_ticket` (`lib.rs:479-491`): minting an `Init` ticket ↦
  `SimpleLog::next(…, Start(rid, input))`. This is how `execute_mut`'s
  precondition plugs into the abstract trace.
- `refinement_consume_stub` (`lib.rs:493-512`): consuming a `Done` token and
  returning the response ↦ `SimpleLog::next(…, End(rid, output))`. **Value
  correctness is discharged here** (`:153-162`):
  ```rust
  assert(response == DT::dispatch_mut_spec(interp(pre).nrstate_at_version(version),
                                           interp(pre).log[version]).1)
      by { state_at_version_refines(interp(pre).log, pre.log, pre.tail, version); }
  ```
  i.e. the returned value equals applying the op to the data-structure state
  obtained by folding the abstract log up to that version; `state_at_version_refines`
  bridges UnboundedLog's `Map`-log and SimpleLog's `Seq`-log.

### How tightly this binds

- `interp` is **total** and the relation is a **function**, so the abstract
  witness is *forced* (`a' = interp(post)`) — there is no existential slack, no
  "choose a matching abstract state". Every reachable concrete state has exactly
  one abstract image.
- The simulation is **lock-step** (each concrete step maps to exactly one
  abstract step, possibly `no_op`) — the tightest forward-simulation form.
- External labels are preserved **verbatim**, so the abstract trace has the
  identical `Start`/`End` sequence as the real run. Combined with Layer 1
  (the exec holds the tokens whose stepping *is* `next_strong`), the SimpleLog
  behavior is pinned to the executable: you cannot exhibit an abstract behavior
  the real code can't produce, and vice versa on externals.

______________________________________________________________________

## Layer 3 — SimpleLog ↔ AsynchronousSingleton: trace refinement (theorem_1)

This layer is **not** a forward functional simulation, and the reason is
instructive. A read's linearization point is **future-dependent**: a read may be
answered at any version between when it was dispatched and the current tail
(`simple_log.rs:178-191`; the `readonly_finish` transition requires only
`current <= version <= pre.log.len()` and `version <= pre.version`). Which version
it linearizes at is only resolvable by looking at the rest of the trace. A
forward simulation with an abstraction function would have to choose the abstract
successor *now*, with no future information — and there is no correct choice.

So `theorem_1` uses a **behavioral / trace refinement** instead. The trait
`SimpleLogRefinesAsynchronousSingleton` (`lib.rs:~701`) requires
`exists_equiv_behavior(a) -> b` with `a.wf() ==> b.wf() && behavior_equiv(a, b)`.
`behavior_equiv` (`lib.rs:674-699`) is bisimulation-up-to-stutter over two
*behaviors* (cons-list traces). The work is `exists_equiv_behavior_rec`
(`linearization.rs:50-181`): it recurses **backward over the behavior** carrying
`r_points: Map<ReqId, LogIdx>` — a guess, for each in-flight read, of the log
index at which it will linearize — and replays the singleton to justify those
points.

**Design rationale for the split.** SimpleLog deliberately *exposes* the read
nondeterminism in its own `readonly_finish` transition. That keeps the hard
UnboundedLog→SimpleLog step (Layer 2) a clean **forward functional simulation**,
and isolates the genuinely future-dependent reasoning into this small
SimpleLog→Singleton layer, where trace refinement with `r_points` is the right —
and necessary — tool.

______________________________________________________________________

## One-paragraph summary

NR stacks three machines. **Layer 1 (theorem_3)** binds the executable to the
live `UnboundedLog` SM by *typing the exec API in the SM's ghost tokens*
(`Init` ticket in, `Done` stub out), so the protocol state is never a free
variable. **Layer 2 (theorem_2)** connects `UnboundedLog` to `SimpleLog` by a
forward simulation whose abstraction relation is the graph of a total projection
`interp`; the obligation is a per-transition commuting square (`refinement_next`)
plus an init base case and an invariant restricting it to reachable states, with
external `Start`/`End` labels preserved and all implementation detail collapsed to
`no_op` stutter — a tight, lock-step, functional simulation. **Layer 3
(theorem_1)** connects `SimpleLog` to the trusted `AsynchronousSingleton` by a
behavioral/trace refinement (`behavior_equiv` + `r_points`), needed because read
linearization points are future-dependent. The whole chain is closed not by a
fused proof but by Verus type-checking each layer's witness against its trait —
the exec speaks tokens Layer 2 refines, which Layer 3 refines to the spec.

______________________________________________________________________

## Anchored index

- Theorems 1/2/3 (trusted markers): `src/lib.rs:66-96`
- exec API in tokens: `execute_mut`/`execute` `src/lib.rs:270-315`;
  `is_update_ticket` `:357-367`; `is_update_stub` `:370-382`
- UnboundedLog ticket lifecycles: `UpdateState` `src/spec/unbounded_log.rs:218-226`;
  `ReadonlyState` `:57-65`
- `UnboundedLogRefinesSimpleLog` trait: `src/lib.rs:439-512`
- `interp` (projection): `src/spec/unbounded_log_refines_simplelog.rs:233-241`
  (helpers `:170-231`)
- `refinement_init`/`refinement_inv`: `:246-261`
- `refinement_next` + case split: `:271-430`
- `refinement_consume_stub` value check: `:120-165`
- SimpleLog SM: `src/spec/simple_log.rs:64`; transitions `:147-278`
  (`readonly_finish` version freedom `:178-191`; `update_add_op_to_log` `:225-235`;
  `no_op` `:276`); `nrstate_at_version` `:323-339`
- `behavior_equiv`: `src/lib.rs:674-699`
- linearization / `r_points` / `exists_equiv_behavior`: `src/spec/linearization.rs:50-181`
  </content>
