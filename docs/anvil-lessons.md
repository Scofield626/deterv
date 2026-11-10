# Lessons from Anvil

Anvil ([anvil-verifier/anvil](https://github.com/anvil-verifier/anvil), read at
commit `e83ea0f`, 12 October 2026) verifies Kubernetes controllers in Verus.
Its proofs use [verus-tla](https://github.com/anvil-verifier/verus-tla), a TLA
embedding in Verus. This note records the coding and proof patterns Anvil uses
most, what they cost, and which of them deterv should adopt for the Remora
protocol and for liveness.

**In short:** Anvil writes each controller as a step function and proves the
executable step equal to a spec step, so all temporal reasoning stays on the
spec. The environment (API server, network, faults, scheduling) is a trusted
state machine. deterv can reuse the step shape and the equality proof when it
connects the Remora port to the protocol model of PR #163. It should not reuse
Anvil's phased temporal-logic liveness proofs, which take 4,000 to 10,300
lines per controller.

Paths below are relative to the Anvil repository unless they start with a
deterv directory. `distributed/protocol/` exists only on the branches of
PRs #162 and #163.

## 1. What Anvil proves

Each controller's top-level theorem is *eventually stable reconciliation* (ESR):

```text
forall cr.  [] desired_state_is(cr)  ~>  [] current_state_matches(cr)
```

If the custom resource `cr` keeps its spec, the cluster eventually matches it
and keeps matching it. The theorem assumes the cluster runs the controller's
model, weak fairness on the relevant actions, and a *rely* condition on every
other controller. The statement lives in `trusted/liveness_theorem.rs` of each
controller, and `proof/liveness/proof.rs` proves it.

## 2. Coding patterns

**C1. A controller is a step function.** The developer implements one trait
(`src/reconciler/exec/reconciler.rs`):

```rust
fn reconcile_core(cr: &K, resp_o: Option<Response<..>>, state: S) -> (S, Option<Request<..>>);
```

Each call consumes the response to the previous request, returns the next local
state, and returns at most one request. The local state is an enum of steps
(`trusted/step.rs`, for example `Init`, `AfterListPods`, `AfterCreatePod(n)`,
`Done`, `Error`) plus the data the next step needs. `reconcile_core` does no
I/O and no waiting.

**C2. The executable step is proved equal to a spec step.** The spec trait
(`src/reconciler/spec/reconciler.rs`) has the same four functions over views.
The executable trait names its model as an associated type `M`, and each method
must prove equality with it:

```rust
fn reconcile_core(cr: &Self::K, resp_o: ..., state: Self::S) -> (res: (Self::S, Option<Request<..>>))
    requires cr@.metadata().well_formed_for_namespaced() && cr@.state_validation(),
    ensures (res.0@, res.1.deep_view()) == Self::M::reconcile_core(cr@, resp_o.deep_view(), state@);
```

`exec/reconciler.rs` follows `model/reconciler.rs` branch by branch. The
executable proof is sequential and local; no temporal formula mentions
executable code. Liveness is proved once, about the model installed in the
cluster (`model/install.rs`).

**C3. A trusted runtime drives the step function.** `src/shim_layer/controller_runtime.rs`
runs `reconcile_core` in a loop on top of kube-rs and Tokio. It is not
verified. The comment on `Cluster::schedule_controller_reconcile`
(`src/kubernetes_cluster/spec/cluster.rs`) lists four duties the model needs
from the runtime. The runtime schedules a reconcile when the resource is
created, requeues it while the resource exists, reads the resource with a
quorum read, and never reconciles a deleted resource. The runtime also has a
`fault_injection` flag (`src/shim_layer/fault_injection.rs`) that crashes the
controller after a configured number of requests during end-to-end tests.

**C4. Wrapper types carry views.** Executable Kubernetes types wrap kube-rs
types. Getters and setters are `external_body` with an `ensures` that relates
the result to the view (`src/kubernetes_api_objects/exec/`, 236 `external_body`
functions). Each controller state type is stored in the cluster model through
`uninterp` `marshal`/`unmarshal` and an `external_body` lemma
`marshal_preserves_integrity` (`model/install.rs`).

**C5. Each controller has the same four directories.**

| Directory | Contents |
|---|---|
| `trusted/` | spec and exec types, the step enum, the liveness theorem, the rely conditions |
| `model/` | spec `reconcile_core` and its installation into the cluster |
| `exec/` | executable `reconcile_core` |
| `proof/` | invariants, liveness, guarantee |

A reviewer reads `trusted/` and the shared cluster model. The theorem assumes
the model is installed, but the model needs no review: a wrong model fails
either the liveness proof or the equality proof of C2. The one exception is
the `external_body` marshalling lemma in `model/install.rs`.

**C6. The trusted API-server model is tested against Kubernetes.**
`src/executable_model/api_server.rs` is an executable API-server model whose
handlers are proved equal to the spec model
(`ensures ret == model::handle_get_request(..)`). `src/conformance_tests/`
sends random get and create requests on ConfigMaps and Secrets to this model
and to a real cluster, and checks that both succeed or both fail.

## 3. Proof patterns

**P1. State machines are data.** `src/state_machine/action.rs` defines
`Action { precondition, transition }`, and `StateMachine` groups `init`, a set
of actions, and a `Step` enum. The cluster (`Cluster::next`) is
`exists step. next_step(s, s', step)`. Each host action is composed with the
network's `deliver` action, so a host step and its sends are one transition.
A `StutterStep` keeps `always(next)` true.

**P2. Faults are actions that a fair action eventually disables.** The network
is a multiset of in-flight messages. Receiving removes one copy, so messages
are delayed and reordered but never duplicated. Each fault is an action guarded
by a flag:

| Fault | Action | Flag | Disabled by |
|---|---|---|---|
| controller crash | `restart_controller` resets local state | `crash_enabled` | `disable_crash` |
| request loss or timeout | `drop_req` replaces a request with an error response | `req_drop_enabled` | `disable_req_drop` |
| external pod changes | `pod_monkey_next` | `pod_monkey_enabled` | `disable_pod_monkey` |

There is no crash action. A crashed controller behaves like one that is not
scheduled until it restarts, so `restart_controller` is enough. A restart
clears the controller's reconciles but keeps its `reconcile_id_allocator`, so
ids stay unique across restarts. Safety invariants are proved with all faults
enabled. For liveness, weak fairness on each `disable_*` action gives one lemma
per fault saying the fault eventually stops
(`src/kubernetes_cluster/proof/failures_liveness.rs`).

**P3. One lemma per safety invariant.** Each invariant `P` gets
`lemma_always_P(spec)` that requires `init`, `always(next)`, and the invariants
it depends on. The body strengthens `next` with those invariants
(`combine_spec_entails_always_n!`), proves
`P(s) && stronger_next(s, s') ==> P(s')` with `assert forall ... implies ... by`,
and closes with `init_invariant`. Invariants that hold for every controller
(unique RPC ids, unique UIDs, well-formed objects) live once in
`src/kubernetes_cluster/proof/` and are reused by all controllers.

**P4. Progress is chained from `wf1` steps.** `src/kubernetes_cluster/proof/wf1_helpers.rs`
specializes `wf1` per host:

```rust
cluster.lemma_pre_leads_to_post_by_controller(spec, id, input, stronger_next, step, pre, post)
```

The caller proves three facts: every step keeps `pre` or reaches `post`; the
fair step reaches `post`; and `pre` enables the fair step. Liveness proofs
chain these lemmas with `leads_to_trans_n!`, split cases with `or_leads_to`,
and use a ranking argument by quantifying over a measure
(`tla_exists(|diff| ...)` with `leads_to_exists_intro`). For VReplicaSet the
measure is the difference between the number of matching pods and the desired
number of replicas.

**P5. Some invariants hold only eventually.** Stale requests sent before the
faults stopped can violate an invariant. `lemma_true_leads_to_always_every_in_flight_req_msg_satisfies`
(`network_liveness.rs`) handles this: if every newly sent request satisfies a
predicate, then eventually every in-flight request does. The proof uses the RPC
id allocator. Requests with ids below the counter at some moment are eventually
handled by the fair API server, and later requests satisfy the predicate when
they are sent.

**P6. Liveness is proved in phases.** VReplicaSet has six phases
(`proof/liveness/spec.rs`). Phase *n* proves `true ~> [] inv_n` under the
invariants of earlier phases. `spec_before_phase_n` is defined by recursion
over the phases and unfolded with `reveal_with_fuel(spec_before_phase_n, 7)`;
`unpack_conditions_from_spec` moves each new `[] inv_n` into the assumption of
the next phase. This only works if every conjunct of the spec is stable, so
each phase needs a `*_is_stable` lemma.

**P7. Controllers compose by rely and guarantee.** Welder
(`src/kubernetes_cluster/proof/core.rs`) gives each controller a `ControllerSpec`
with its ESR, guarantee, rely on each other controller, environment rely,
liveness dependency, fairness, and membership condition. A rely is a predicate
over the requests another controller may send. For example, no other
controller creates a pod owned by a VReplicaSet (`trusted/rely_guarantee.rs`).
`compose` and `compose_dep` combine two proved sets of controllers, the second
when one set's ESR is the other's liveness dependency.

**P8. Fairness cannot prove progress under version races.**
`discussion/fairness/fairness-on-controller-race.md` gives a loop that reads
an object and writes it back only if its version is unchanged. The loop
starves under both weak and strong fairness, because another controller can
write between every read and write. Anvil avoids the problem with its rely
conditions: other controllers must not update pods that a VReplicaSet owns.

**P9. Proof engineering.** 106 lemmas use `#[verifier(spinoff_prover)]`. CI
raises the solver limit from Verus's default `rlimit` of 10 to 100, and 45
lemmas set their own limit: 16 with `rlimit(100)` and 29 with `rlimit(200)`.
Lemmas call other lemmas explicitly; broadcast lemmas are rare. `temp_pred_equality` rewrites
temporal formulas, and n-ary macros (`leads_to_trans_n!`, `stable_and_n!`)
replace long chains of binary rules.

## 4. What it costs

Lines per controller, counted with `wc -l` (comments included):

| Controller | `trusted/` | `model/` | `exec/` | `proof/` | of which `proof/liveness/` |
|---|---:|---:|---:|---:|---:|
| VReplicaSet | 692 | 330 | 467 | 8,638 | 5,852 |
| VDeployment | 954 | 391 | 645 | 10,897 | 7,031 |
| VStatefulSet | 921 | 853 | 1,699 | 13,723 | 10,322 |
| RabbitMQ | 852 | 1,845 | 2,410 | 9,004 | 3,979 |

All controllers share the cluster spec (3,108 lines), the cluster proof library
(6,631 lines), and verus-tla (3,543 lines). Liveness takes most of each proof
directory. Its lemmas carry long `requires` lists: the first lemma of
VReplicaSet's `proof/liveness/terminate.rs` has 24 `spec.entails(..)`
hypotheses, and the file has 178 such lines.

## 5. What deterv should adopt

**A1. Prove each Remora port handler equal to one protocol transition.** The
`Cluster` machine in `distributed/protocol/machine.rs` (PR #163) has one
transition per atomic host operation: `assign_versions` and `forward_txn` on
the coordinator (the port's primary), and `handle_txn`, `send_request`,
`handle_request`, `send_reply`, `handle_reply`, and `execute` on a proxy. Each
calls a spec function in `host.rs`. Following C1 and C2, each port handler in
`distributed/unverified/` should prove that its effect equals one of these
transitions. `host.rs` then needs no review for safety, for the reason given in C5:
`theorem_results_serial` assumes `reachable(s)` of this machine, and the port
is proved to take only its steps.

Plain equality, as in C2, is not enough here. Anvil runs one reconcile per
resource at a time. Both Remora hosts share state across Tokio tasks
(`DashMap` with `tokio::spawn` in `primary/shared_obj_txn_forwarder.rs` and
`proxy/node.rs`), and `Cluster` is a plain `state_machine!`. Shared state needs
a tokenized machine whose steps refine `Cluster`, so that each handler takes
one step atomically. Execution on a proxy keeps deterv's permit proofs. Anvil
has no concurrency inside a host to learn from here.

**A2. Write down the networking code's duties.** C3 states on a model action
what the trusted runtime must do. For Remora, the networking code in
`distributed/unverified/networking/` has one safety duty: a handler receives
only packets some host sent, and handles each in one atomic call. Sending
every packet a handler produces is a liveness duty. Both belong in
`docs/verus-tcb.md`.

**A3. Add host restarts as a transition before claiming crash safety.** The
protocol's `sent: Set<Packet>` only grows, and a packet can be received any
number of times, so safety already covers packet loss, delay, reordering, and
duplication. Anvil's multiset removes a packet on receipt and does not cover
duplication. But `Cluster` has no host restart, so its safety holds only for
hosts that never crash. Following P2, a restart transition should reset a
host's volatile state, keep its monotone counters, and stay enabled while
safety is proved. The flag and disable action of P2 matter only for liveness.

**A4. Test trusted models against the real system.** C6 suggests a check for
deterv's trusted store and pool contracts (`docs/verus-tcb.md`). Write an
executable model, prove it equal to the spec contract, and run it beside the
real store on the same inputs. Anvil's version compares only success or
failure; comparing returned values would test more. deterv's mutation tests
(`tests/mutations/`) show that each specification rejects broken code. Anvil
has no counterpart.

**A5. For Remora liveness, state runs over `Cluster` states.** PR #155 states
liveness over runs `spec_fn(nat) -> Progress`, after Lion, and assumes
progress of the pool directly (`pool_fair`). That form needs no transition
relation and avoids P6's stability lemmas. Remora liveness needs a different
shape: runs over `Cluster::State`, each consecutive pair a `Cluster` step, with
fairness assumed per transition. `machine.rs` has only finite behaviors today.
With that shape, three Anvil steps carry over in first-order form: P4's three
`wf1` facts as the per-step lemma, P5's argument that stale packets are
eventually handled (using a monotone counter), and P4's ranking over a measure.

P8 does not affect the optimistic runtime. Its validator retries a stale
speculation once with no concurrent commit
(`verified_optimistic_rt/validator.rs`, `accept_speculation`), and PR #155
proves its `finish` live without a fairness assumption on retries.

## 6. What deterv should not copy

- **Phased liveness proofs.** P6's `spec_before_phase_n`, fuel, and stability lemmas
  follow from the TLA embedding. First-order runs (A5) do not need them.
- **One hypothesis per invariant.** In first-order liveness, prove once that
  the machine's invariant holds at every step of a run. Lemmas then use the
  single fact `inv(run(i))` instead of P6's lists of `spec.entails(always(..))`.
- **Type erasure.** C4's `uninterp` `marshal`/`unmarshal` adds one trusted
  lemma per state type. deterv's generic `Cluster<V, R>` needs none.
- **A higher solver limit.** deterv verifies at Verus's default `rlimit` of 10.
  Anvil's CI limit of 100, with 45 per-lemma overrides on top, lets slow
  proofs pass CI.
