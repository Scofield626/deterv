# Value Refinement — Paper Notes (distilled for systems readers)

High-level insights and section-by-section paper changes for the value
refinement work. Companion to the implementation plan in
[value-refinement-design.md](value-refinement-design.md) and the trust
inventory in [verus-tcb.md](verus-tcb.md). This document hides verification
mechanics; it states what changed in the argument and why.

## The one conceptual correction

The original plan put the store↔version coupling **inside the per-object
invariant $I_o$**. The implementation does **not** do that, and could not:

1. The per-object invariant is a Verus `AtomicInvariant` whose predicate is a
   pure function of its own contents — it cannot name the external store handle
   or the global log, so `store@[o] == ref_val(log, o, v)` is not expressible
   there.
1. The version token (`WritePermit`) lives inside a tokenized state machine;
   threading a value into it would have meant making that machine generic — a
   large, risky change, not "bare-minimum."

Instead the coupling is a **witness token**: the commit's physical write returns
a trusted proof token attesting "the store now holds these values," and that
token is what the commit step surfaces and what rides the producer→consumer
handoff. **`I_o` was not touched at all.**

For the paper this is a *cleaner* story, and it makes the §4.7 orthogonality
claim literally true: the per-object invariants and the entire ordering proof
are unchanged; the value layer is purely additive and composed on top at the
spec level — "localize then compose," applied a second time, with zero
entanglement into the existing layer.

## The distilled insight (intro / §3)

> Determinism splits cleanly into two orthogonal questions — *when* each object
> advances (ordering, proved per-object under concurrency) and *what* value it
> holds at each version (a sequential function of prior values). The runtime
> never reasons about the global log; each layer is localized and the two are
> composed only in the proof. Tying the proof to the physical store needed just
> one new ingredient: the commit's physical write emits a transferable fact
> about the store's contents, handed between tasks on the same path that already
> carries write authority.

## The mechanism, corrected (appendix / authors' reference)

The three implementation pieces, adjusted from the original sketch to match what
was built.

**(1) No new clause in $I_o$ — the coupling is a witness returned by the
physical write.** `apply` returns a trusted token meaning "the store maps each
written object to the value just applied." `commit_effects` returns that token;
its postcondition states the store reflects the writes. The token *cannot be
fabricated in verified code*, so it can only come from a real `apply`. That is
what makes the write load-bearing — not the re-closing of $I_o$. Comment out
`apply` and the postcondition becomes unprovable. (Stronger than the original
sketch: the witness can't be forged, so there is no ghost-bookkeeping path
around the physical write.)

**(2) The `task.run` determinism contract exists, in *log-free* form.** It lives
on the task-body boundary and says `writes[o] == task_fn(task_id, reads)[o]` —
each written value is the shared `task_fn` applied to the values the task read.
The `ref_val(log, …)` clauses from the sketch are *not* in the runtime contract
(they reference the global log, which the runtime never holds); they live in the
spec-level composition. The one-line assumption — "a task is a deterministic
function of the values it reads" — is unchanged; only its placement moved (local
at runtime, log-level only in the proof).

**(3) Read side as proposed; write side gains no precondition.**

- *Read side:* the slot for $(o, v)$ carries a value witness alongside the
  version token. The producer deposits it on commit; the consumer withdraws it
  and uses it to establish what it read. Single-consumer, GC-after-consumption.
  Multi-reader would need a shared/fractional read permission — flagged as a
  known gap.
- *Write side:* `commit_effects` did **not** gain a `writes[o] == ref_val(o, v+1)` precondition. Its body is structurally unchanged (`apply`, then the
  ghost version commit); the new content is the returned witness and its
  postcondition. "Writes are the reference values" comes from the determinism
  contract and is assembled at the spec level, not demanded at commit.

**Corrected chain** (replaces "run produces reference writes → commit
re-establishes $I_o$"):

> run produces `task_fn(reads)` (determinism) → the physical write yields a
> witness coupling the store to those writes → commit returns the witness → the
> worker combines witness + determinism to conclude the store holds
> `task_fn(reads)` for each object → a separate spec-level lemma composes this
> value layer with the existing version refinement to get *store equals
> `sequential_exec(log)`*.

## Paper changes, section by section

**§4.2 (Specification).** Keep as planned — the assumption statement and the
store-equality theorem are accurate; the theorem is now backed, with the value
half as a separate, composed argument.

> We assume each task is a deterministic function of the values it reads, with
> no other sources of nondeterminism; formally, every task body refines a
> spec-level function `task_fn`, and `sequential_exec` is defined in terms of the
> same function. Under this assumption, global determinism states that the
> *store state* the runtime produces under any schedule equals the state
> `sequential_exec(log)` produces.

**§4.4.** Rewrite away from "the invariant couples authority to store." The
coupling is established at each commit and carried forward by the per-slot
witness, not maintained continuously inside the per-object invariant.

> Each commit establishes a local fact — *the store's value for $x$ is the
> reference value of $x$ at the version just committed* — and hands it to the
> next owner of $x$ alongside the version token. The per-object ordering
> invariant is unchanged; the value coupling is a separate fact produced at
> commit time and transferred through the same single-owner handoff.

**§4.5.** Correct the load-bearing mechanism (high-level, no token jargon).

> The commit step now carries a proof obligation that the physical store
> reflects the values being committed. The only operation that can discharge
> this obligation is the physical write itself; the proof cannot be completed by
> ghost bookkeeping alone. Consequently `store.apply` is no longer erasable —
> removing it breaks verification. This is precisely what ties the theorem to
> the real store rather than to version counters.

**§4.7 (Refinement).** Keep the orthogonality framing — now literally true — but
recast "store agreement" as a composed spec-level lemma, not the conjunction of
$I_o$.

> The value layer is established independently of the ordering proof and
> The commit step now carries a proof obligation that the physical store
> 11 > reflects the values being committed> composed on top of it. A *store-agreement* lemma shows that, reconstructing
> the execution step by step, every object holds `ref_val(log, o, head[o])`;
> composed with the existing trace lemma (head matches the reference version
> count) and the determinism assumption (reference values match
> `sequential_exec`), the physical store equals `sequential_exec(log)`. Crucially
> this functional argument is *orthogonal* to the concurrency argument: the
> ordering lemmas are unchanged, and the value layer adds no new reasoning about
> schedules — it is a sequential argument riding on top. This is the §3
> "localize then compose" principle applied a second time.

## Mapping to the code (for reviewers / artifact)

| Paper concept | Implementation |
|---|---|
| `task_fn`, `sequential_exec` share one task definition | `framework/value_model.rs`: `task_fn`, `value_execution` |
| reference value `ref_val(log, o, v)` | `framework/value_model.rs`: `ref_val` + `lemma_ref_val_matches_value_execution` |
| commit emits a store-contents fact (load-bearing write) | `framework/store.rs`: `StoreWitness`, `apply`; `concurrent_boundary.rs`: `commit_effects_concurrent` |
| determinism contract on task bodies | `verified_rt/task.rs`: `invoke_task_body_with_store` |
| value witness handed producer→consumer per slot | `framework/store.rs`: `StoreSlotWitness`; `verified_rt/authority_cell.rs`: `publish_permit`/`wait_and_take` |
| store-agreement, composed with version refinement | `framework/value_refinement.rs`: `valid_value_trace`, `theorem_store_determinism` |

Status: implemented and verified — `94 verified, 0 errors`, 25 tests pass.
