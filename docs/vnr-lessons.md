# Lessons from Verified Node Replication

[Verified Node Replication](https://github.com/verus-lang/verified-node-replication) (VNR) is the Verus team's port of IronSync's node-replication proof.
This note records what its structure suggests for deterv, what deterv already does, and what remains.
It was written against VNR `7708c7f` and deterv `origin/verus` `424023c`.

## How VNR Is Organized

**One trusted file states the result.**
`verified-node-replication/src/lib.rs` holds everything a reviewer must trust, each item marked `#[verus::trusted]`:

| Item | Role |
|---|---|
| `trait Dispatch` (lib.rs:132) | User contract: each exec operation is paired with its spec function |
| `trait NodeReplicatedT` (lib.rs:230) | Public API contract: `new`, `register`, `execute_mut`, `execute` |
| `state_machine! AsynchronousSingleton` (lib.rs:547) | The specification the implementation refines |
| `trait UnboundedLogRefinesSimpleLog` (lib.rs:440) | One refinement step as `interp`, `refinement_init`, `refinement_next`, `refinement_inv` |
| `theorem_1..3` (lib.rs:67–92) | Each ensures that a proof type implements one of the traits |

The theorems are empty shells.
Their force comes from the traits: a proof type must implement every proof function with the stated contract.
The implementation lives elsewhere, for example `impl UnboundedLogRefinesSimpleLog for RefinementProof` in `spec/unbounded_log_refines_simplelog.rs:51`.

**Refinement is proved between state machines, without exec code.**
The chain is `AsynchronousSingleton` ← `SimpleLog` ← `UnboundedLog`.
`CyclicBuffer`, `FlatCombiner`, and `RwLockSpec` are tokenized state machines for implementation detail.
The exec layer only performs token transitions; it carries no refinement reasoning.

**The user contract is a trait.**
`Dispatch::dispatch_mut` ensures `dispatch_mut_spec(old@, op) == (new@, ret)`.
A data structure proves this once, so the library never needs a separate determinism premise.

**Ghost state hides behind `wf()`.**
`NodeReplicated` owns the log, replicas, and state-machine instances.
Callers see `self.wf()`, `tkn.wf(replica)`, and a ticket that becomes a stub.

**Contracts have names.**
`is_update_ticket`/`is_update_stub` (lib.rs:357) and `append_pre`/`append_post`/`execute_pre`/`execute_post` (exec/log.rs:1720) are defined once and reused by every caller.

**State transitions use struct update.**
`add_ticket` (lib.rs:389) states `post == UnboundedLog::State { local_reads: pre.local_reads.insert(..), ..pre }`.
Fields not mentioned are unchanged, so no frame condition is written by hand.

## Status in deterv

| Lesson | deterv now | Status |
|---|---|---|
| Trusted code marked in source and counted | `#![cfg_attr(verus_keep_ghost, verus::trusted)]` on trusted files; `scripts/verus-line-count.sh` (#125) | Done |
| Specifications separated from proofs | `framework/spec` vs `framework/proof`; runtime `spec.rs` vs `refinement.rs` (#130, #131) | Done |
| L1: name repeated contracts | `spawn_requires` (task/spec.rs) and `registered_task` (vdc/spec.rs) state the spawn contract once | Done |
| L2: transitions without hand-written frames | `VdcView` struct updates replace the frame lists | Done |
| L3: one runtime handle with `wf()` | `Runtime` (verified_rt/runtime.rs) owns the pool, store, controller, its state, and authorities; proof-level `VdcState::finish` and `record_completion` probes keep `VdcState` | Done |
| L4: one trusted statement for both runtimes | `DeterministicRuntime` (framework/spec/runtime.rs); both runtimes' `Runtime::finish` implement it, and `theorems.rs` names them | Done |
| L5: task contract as a trait | `Task` and `TaskView` (framework/spec/task.rs); both runtimes take the same task type | Done |

## L1: Name the Spawn Contract

**Now.**
`spawn_task` (verified_rt/task/mod.rs:130), `spawn_task_detached` (:215), and `spawn_task_impl` (verified_rt/task/spawn.rs:75) repeat the same 18-line `requires` and a 20-line `ensures`.
Any change to the registration contract must be made three times.

**Change.**
Define two open spec functions:

- `spawn_requires(..)` in `verified_rt/task/spec.rs` — the shared precondition: controller agreement, `VdcState` well-formedness, task-ID freshness, registered-version agreement, version bounds, and authority agreement.
- `registered_task(..)` in `verified_rt/vdc/spec.rs` — the shared postcondition, also used by `Vdc::register_task_bundle_with_state`: controller agreement, unchanged task-ID allocation and completions, the log extension, the registered view, and `keeps_outputs`.

Each function then states only its own clauses: the closure clauses (`body.requires`, `deterministic_body`) and its result.
The predicates stay `open`, so callers see the same conjuncts and no proof should change.

**Acceptance.**
The three signatures each state the shared contract once by name; verification, negative tests, and mutation tests pass unchanged.

## L2: Write VdcState Transitions as Struct Updates

**Now.**
`VdcState` (verified_rt/vdc/spec.rs:152) exposes ten closed accessors.
Each proof transition restates seven to nine unchanged accessors:
`record_allocation` (:229), `claim_terminal` (:246), `record_initial_permits` (:266), `record_registration` (:311), `close` (:536), and `record_completion` (:572).
Their callers repeat the same frames: `join_with_state`, `collect_terminal_permit`, `spawn_task*`, and the `Vdc` methods in `history.rs`, `cells.rs`, and `controller.rs`.
About 110 lines in `verified_rt/` have the form `x() == old(s).x()`.

**Change.**
Group the ghost fields into one view and state each transition as a struct update, as VNR's `add_ticket` does:

```rust
pub ghost struct VdcView {
    pub closed: bool,
    pub claimed_terminal_objects: ISet<ObjId>,
    pub registered: IMap<ObjId, SeqNum>,
    pub log: Seq<Transaction>,
    pub completed: ISet<TaskId>,
    pub allocated_task_ids: ISet<TaskId>,
    pub auth_ids: IMap<ObjId, AuthorityId>,
    pub cells: IMap<ObjKey, InstanceId>,
}

pub(super) proof fn record_allocation(tracked &mut self, id: TaskId)
    requires old(self).wf(),
    ensures
        self.wf(),
        self@ == VdcView { allocated_task_ids: old(self)@.allocated_task_ids.insert(id), ..old(self)@ },
```

`VdcState` keeps its tracked fields, `initial_permits` and `receipts`, outside the view.
Their frames stay explicit: putting `receipt_slots()` in the view would need a computed projection that costs more lines than its six frame lines.
The existing accessors become open projections of the view, so callers that use one accessor keep compiling.
Callers whose frame lists only forward a transition's frame use the same struct-update form.
`finish_run` keeps its ensures: it is a trusted statement, and the struct-update form would strengthen it without saving lines.

`state_machine!` is the fuller VNR form, with per-transition inductiveness checks.
It is deferred to L4, where a step-wise refinement needs its `next` predicate.
Introducing it now would duplicate the inductiveness arguments already in each proof function.

**Acceptance.**
No public theorem's meaning changes.
Frame lists of unchanged `VdcState` accessors disappear from transitions and their callers.
Mutation patches still apply and still fail at the intended obligation; if a patch's context moves, its context may be updated, but its mutation and expected error stay the same.
The trusted line count does not change.

## L3: One Runtime Handle

**Now.**
`spawn_task` takes the pool, the store, `&mut Vdc`, `Tracked<&mut VdcState>`, `Tracked<&Authorities>`, and `Ghost<TaskSemantics>`.
Callers maintain `cells_match`, `authorities.wf()`, and `genesis_auth_ids_agree` themselves.
`tests/support/runtime.rs` returns a five-element tuple of handles.
`docs/coding-style.md` lists public APIs that expose proof transport objects as an anti-pattern.

**Change.**
Bundle the pool, store, controller, controller state, and authorities into one `Runtime` with `spec fn wf()`.
Its `wf` holds the agreement facts callers now maintain.
The API becomes `Runtime::new`, `spawn`, `join`, and `finish`; `finish` is today's `finish_run`.
L1 and L2 make this step smaller, because the bundled contract becomes `self.wf()` plus a few named predicates.

**Result.**
`Runtime<S>` in `verified_rt/runtime.rs` owns the pool, the store, the controller, its `VdcState`, and the setup `Authorities`.
Its open `wf()` is `state().wf()` and `agrees()`, which holds `cells_match`, `allocations_wf`, `Authorities::wf`, and agreement between recorded authority IDs and their handles.
`Runtime::new` builds the controller, authorities, and initial permits in verified code; the harness `init_runtime` only creates the pool and store.
Each contract is `self.wf()` plus named predicates.
`spawn_requires(state, id, view)` now states only the per-task conditions, and `registered_task(old_state, state, ..)` only the change to the history.
Task inputs are open: `inputs(view)` reads `store_view()` under `state().auth_ids()`, so the spawn result is stated over the runtime's own store, as `task_inputs(*store, ..)` was.
Every mutating operation also ensures `same_inputs(old(self))`: the store and recorded authority IDs stay fixed.
`finish` is `finish_run` over `self.state()`; `docs/verus-tcb.md` maps each clause.
Its only clause without a counterpart, an unchanged `vdc.next_id()`, framed a counter that is now private.
The spawn contracts drop the same frame through `registered_task`, and `next_task_id` drops its frame on the private pending cells.

The API has four methods beyond `new`, `spawn`, `join`, and `finish`:

- `next_task_id` keeps allocation separate, so ID exhaustion stays out of the spawn contract.
- `spawn_detached` serves the open-loop benchmark, as `spawn_task_detached` did.
- `store` reads values outside tasks.
- `into_pool` hands the pool to a closure that shuts it down, which verified code cannot do.
  The controller is dropped after the closure returns, so the open-loop benchmark's timer excludes it, as before.

The free functions `spawn_task`, `spawn_task_detached`, and `finish_run` are gone, as are `TaskHandle::join`, `Vdc::new`, `genesis_auth_ids_agree`, and `task_inputs`.
`Vdc`, `join_with_state`, `collect_terminal_permit`, and the controller's state-threading methods are crate-internal.
Tests, benchmarks, and the exec invalid-caller checks use `Runtime`.
`tests/verus/vdc_ownership.rs` now probes the `Runtime` contracts:

- Double close is a second `finish`, and allocation after close is `next_task_id` after `finish`; both fail at the not-closed precondition.
- A double terminal claim is a duplicate terminal slot, which fails at `finish`'s distinct-terminal precondition rather than at `take_terminal_cell`'s claimed-once guard.
  That guard is crate-internal; `finish` reaches it only with distinct slots.
- A repeated first access is a second `spawn` at the initial version, which fails at `spawn_requires`.
  The positive check no longer asserts the registration bundle's initial permit; `spawn`'s proof consumes that permit to acquire the task's input.

The trusted line count stays at 473.

**Left.**
Four proof-level probes in `tests/verus/completion.rs` still take `VdcState`.
They test `VdcState::finish` and `record_completion` with foreign or incomplete evidence that no `Runtime` caller can supply, so they have no `Runtime` form.

## L4: One Trusted Statement for Both Runtimes

**Now.**
`Runtime::finish` (verified_rt/liveness.rs:59) ensures completed task IDs and serial object versions.
Stored-value equality for the pessimistic runtime is a written argument (`docs/task-semantics.md`).
`run_epoch_to_completion` (verified_optimistic_rt/liveness.rs:17) ensures serial results and stored values.
The two runtimes prove different statements, and no single file states the top-level result.

**Change.**
Add one trusted module that states the result as a trait, as VNR's `lib.rs` does.
Its finishing operation ensures that results and stored values equal `sequential_outputs(initial, task_semantics(tasks))`.
Each runtime implements the trait, and two empty theorems require those implementations.
This depends on L3 for the pessimistic runtime's interface and on a proved pessimistic value refinement.
A step-wise refinement can then replace the count argument: a `state_machine!` for the controller history, with `interp(s) = sequential_execution(s.log)` and `refinement_init`/`refinement_next`.

**Result.**
`DeterministicRuntime<S, T>` in `framework/spec/runtime.rs` (trusted) states the result for tasks of type `T` on a store of type `S`: `finish` requires `wf()` and ensures that its results and `final_state()` are those of `sequential_outputs(init_state(), task_semantics(tasks()))`.
Both runtimes stream, so `finish` takes no arguments.
The pessimistic `spawn` keeps one handle per task, and the handle holds the task, so `tasks()` reads the handles; `finish` joins them and no longer collects final permits, which only the version theorem `VdcState::finish` used.
The optimistic `submit` queues the in-flight epoch and, once it is full, seals it and returns its results; the store changes only when an epoch seals, so `init_state()` and `final_state()` are its values.
The store is an `Arc` shared read-only with the workers; `merge_exclusive` writes it after they join.
A panicking task makes `finish` panic through the trusted `propagate_panic`, so the statement needs no no-panic hypothesis.
`theorems.rs` (trusted) holds two empty theorems that name both `Runtime` types; `docs/verus-tcb.md` lists what each implementation defines.
The pessimistic implementation rests on `lemma_serial_values`, the value refinement in `docs/task-semantics.md`.
The step-wise `state_machine!` refinement was not added: the value proof inducts over log prefixes with `version_after`, and a state machine would duplicate the history that `VdcState` already holds.
The trusted line count rises from 528 to 567: the 26 lines of `framework/spec/runtime.rs`, the 9 of `propagate_panic`, and 4 more for `merge_exclusive` than for `reclaim_store`.

**Left.**
`holds_writes` is sound only if each permit version is applied once: outside `framework/`, visibility and linear permits enforce it; inside, it is an audit of one call.

## L5: The Task Contract as a Trait

**Now.**
The pessimistic runtime takes a closure, a ghost `TaskSemantics`, and `deterministic_body` (framework/store.rs:332).
The optimistic runtime takes a closure, a ghost `Seq<TaskSemantics>`, and `deterministic_optimistic_task` (verified_optimistic_rt/speculation/spec.rs:30).
The test harness supplies semantics with `Ghost::assume_new()` (tests/support/runtime.rs).

**Change.**
Define a task trait, in the style of `Dispatch`, that pairs `spec fn semantics` with an exec `run`.
`run` ensures that its output equals `semantics` of the view's inputs.
Both runtimes then accept the same task type, and the separate determinism premises disappear.
The open design question is the view: `TaskStore::read` takes `&self` and checks a declared access set, while `ReadView::get` takes `&mut self` and records reads.
A small view trait over `&mut self` would cover both.

**Result.**
`framework/spec/task.rs`, a trusted file, defines two traits:

```rust
pub trait TaskView<V> {
    spec fn state(&self) -> IMap<ObjId, V>;
    spec fn reads(&self) -> ISet<ObjId>;
    fn get(&mut self, object: ObjId) -> (value: Option<V>)
        ensures
            value == old(self).state().get(object),
            final(self).state() == old(self).state(),
            final(self).reads() == old(self).reads().insert(object);
}

pub trait Task<V> {
    type Output;
    spec fn semantics(&self, state: IMap<ObjId, V>) -> TaskOutput<V, Self::Output>;
    fn run<View: TaskView<V>>(&self, view: &mut View) -> (out: (Self::Output, Vec<(ObjId, V)>))
        ensures
            self.semantics(old(view).state()).result == out.0,
            self.semantics(old(view).state()).writes == out.1@,
            forall|other: IMap<ObjId, V>|
                values_agree_on(old(view).state(), other, final(view).reads())
                    ==> #[trigger] self.semantics(other) == self.semantics(old(view).state());
}
```

`semantics(state)` is the task's result and ordered writes when it is invoked on store state `state`.
The serial reference passes the store that the preceding tasks left; a runtime passes its view's state instead.
That state need agree with the serial one only on the objects read: the last clause says they determine the semantics, and `get` records each in `reads()`.
The pessimistic view's state holds only the declared objects, and its `get` panics on any other.
The optimistic view's state is the whole epoch-start store, and the validator checks the recorded reads, so it needs no declared read set.

`run` is generic over the view, so both runtimes invoke one task type, and its semantics does not depend on the view.
It takes `&self`, so the optimistic validator can invoke a task again on retry, and it has no precondition.
The view trait answers the open question.
`TaskStore` tracks no reads: its `reads()` is the declared objects, because `get` panics through `reject_access` on any other.
`ReadView` implements it with its existing read log, a `Vec` that the validator checks.
`TaskStore::read` and `inputs` became `get` and `state`; `ReadView::get`'s contract moved into the trait.
`call_task` became `invoke_task`, matching `Execution::invoked`.
`task_semantics(tasks)` lists each task's semantics in the closure form that the shared theorem takes.

Two choices keep the contract plain:

- `reads()` is a set, so a task proves read coverage without hints; `read_set` stays in the optimistic runtime.
- The first two clauses are the last one's instance at the view's own state.
  Without them, Verus cannot instantiate the quantifier through `call_ensures`; field-wise, they keep automatic extensionality for `writes`.

The public runtime APIs take tasks instead of closures and ghost semantics:

- `Runtime::spawn` and `spawn_detached` take `body: T` with `T: Task<S::Value, Output = R>`.
  The `Ghost<TaskSemantics>` argument, the `body.requires` clause, and `deterministic_body` are gone.
  The result clause is `handle.result() == body.semantics(old(self).inputs(view)).result`.
- `run_epoch` and `run_epoch_to_completion` take `Vec<T>`.
  The callback-precondition clause, `deterministic_optimistic_task`, and the `Ghost<Seq<TaskSemantics>>` argument are gone.
  `run_epoch_to_completion` and `EpochOutput::lemma_serial_results` ensure equality with `sequential_outputs(initial, task_semantics(tasks))`.
  `lemma_serial_results` no longer takes a `semantics` argument.

The optimistic proof keeps its shape.
`Execution::invoked` names `call_ensures(T::run::<ReadView<S>>, ..)` where it named the closure's `ensures`, and the trusted `invoke_task` states the same for its `Some` result.
`lemma_matches_semantics` derives the task's semantics and read coverage from that postcondition, so it needs no premise.

Verified tests define small task types: `CopyTask` in `tests/verus/task_semantics.rs`, `Probe` in `tests/verus/optimistic_contract.rs`, `WriteBoth` and `Noop` in the refinement test, and `Noop` in `tests/verus/vdc_ownership.rs`.
`CopyTask` states its semantics inline, and the file's other copy proofs use it, so `copy_spec` and `lemma_copy_reads` are gone.
`shared_task` in `tests/verus/optimistic_contract.rs` passes one `Probe` value to `Runtime::spawn` and to `run_epoch` and checks both results against its `semantics`.
Unverified closures go through one adapter in `tests/support/runtime.rs`.
`Unchecked<F>` implements `Task` with an `uninterp` `semantics` and an `external_body` `run`, which assumes the deterministic-task contract.
Its closures read through `Reader`, an `external_body` wrapper around the view's `get`.
The smoke tests, the optimistic smoke test, and both benchmark drivers use it; `Ghost::assume_new()` is gone.
Benchmark closures now implement `Fn`, and each read through `Reader` costs one dynamic call.
In seven alternating saturated `compare` verified-optimistic runs (4 workers, 10 objects per request, no work), median throughput went from 743.8k to 740.9k requests/s, within the run-to-run spread.

Ten mutation patches changed:

- `optimistic/missing_read_coverage` removes read coverage from `Task::run` instead of from `deterministic_optimistic_task`; it still fails in `speculation/proof.rs`.
- `optimistic/discarded_reads`, `stale_retry_read`, and `unchecked_serial_output`, and `task/stale_copy_input` and `substituted_application`, have new context; their mutations and errors are unchanged.
- `optimistic/omitted_read` and `wrong_read_object` mutate the same lines of `ReadView::get`.
  Verus now reports the failed postcondition at its declaration in `framework/spec/task.rs`, so their `# expect:` file changed.
- `task/wrong_body_read` and `wrong_body_task` mutate `CopyTask::run` and `CopyTask::semantics`.
  Each used to fail at the closure's own postcondition or at `assert(deterministic_body(..))`; both now fail at `Task::run`'s postcondition in `framework/spec/task.rs`.

The negative case `reject_optimistic_precondition`, which passed a closure with `requires false` to `run_epoch`, is gone: `run` has no precondition to reject.

The trusted line count rises from 473 to 498.
`framework/spec/task.rs` grows from 83 to 109 lines: the two traits and `task_semantics`.
`invoke_task` loses its closure precondition, but its longer name wraps the signature, so `verified_optimistic_rt/speculation/mod.rs` drops only from 14 to 13.
`deterministic_body` and `deterministic_optimistic_task` sat in mixed files outside the count.

**Left.**
Pessimistic stored-value equality was a written argument; `lemma_serial_values` now proves it.
A task cannot state a precondition; a task that needs one must establish it from its own fields.
Pessimistic tasks also had to prove read coverage, which the pessimistic value proof now uses.
`run` takes `&self`, so the pessimistic runtime no longer accepts `FnOnce` bodies: a task that moves captured data into its output must clone it.

## Order

1. L1 and L2 — mechanical, no change to any theorem.
2. L3 — interface change, no proof change.
3. L5, then L4 — the redesign that makes both runtimes prove one statement.

## What Not to Copy

- VNR's large files: `exec/log.rs` and `spec/unbounded_log.rs` are about 2,000 lines each; deterv's small modules suit Verus better.
- Empty `implements_X() -> true` theorems without traits whose proof functions carry the content.
- Mapping comments to an earlier implementation; VNR's Dafny cross-references serve its port, not deterv.
