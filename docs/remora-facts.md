# Remora: facts on the wire, permits on writes

This adoption keeps **per-object +1**. A version is the genesis version plus
that object's access count in the fixed consensus log G. The primary,
dependency controller, and executor retain their existing `SeqNum::next` rule.
It is not a Lamport timestamp or a transaction index.

## What a fact means

`value(G, object, version)` is the value in sequential execution at any prefix
with that version. `lemma_same_version` proves the choice of prefix irrelevant:
if the version did not change, no intervening task accessed the object, and
well-formed tasks write only their declared objects. `known_version` excludes
labels that never occur in G, including labels beyond its end.

A store or reply contains only facts. Export filters a snapshot by the requested
version. Import copies an existing fact. A task checks each input's assigned
version and retains those values in a snapshot; its semantics then creates
facts at per-object +1. The snapshot may be gathered across different physical
times: each checked value independently names the correct sequential input.

Signals do not appear in this value argument. Owner hints do not appear either.
A wrong hint may consume the wrong wait slot or strand a request, but it cannot
justify using a value at a different version. Transport must not forge facts.
Plain TCP and deserialization do not prove authenticity or value correctness.

## The runtime change

The primary-side processor inserts a pending `(object, version)` before sending
a fetch request. Both processors share that pending map. The reply handler:

1. Removes the exact pending key; absent keys are dropped.
2. Installs the object only if its version is strictly newer than the stored
   version, with comparison and replacement under one DashMap entry lock.
3. Signals exactly the installed version, after its write.

An empty reply does nothing. A mixed-version reply handles each object
independently. A late reply consumes its permit even when it cannot advance the
slot. An equal-version copy does not republish a consumed notification. Failed
real executions do not signal outputs they never wrote.

The import permit is one-shot **per issuance**. Scheduling another request can
reinsert a key. The strictly-newer check prevents duplicate import writes while
the stored version is equal or newer. Ordinary transaction commits still use
the existing unconditional store API; this patch does not prove all writes
monotonic or provide transaction write permits.

## Verified model and its limits

| Component | Established property |
| --- | --- |
| `spec.rs` and `proof.rs` | Version/value uniqueness, export and import fact preservation, checked-input agreement, execution facts, completed-prefix result refinement |
| `boundaries.rs` | One-shot receive per issuance, exact signal label, sent-fact closure and receive provenance, final-state projection |
| Rust regression tests | Empty, mixed, unsolicited, duplicate, wrong-version, equal-version and late replies; registration before blocked send; no signal after failed execution; cluster results across placements |

The proofs are checked by `scripts/verus-check.sh`. The positive and negative
caller tests run through `scripts/verus-negative-tests.sh`. No new `assume`,
`admit`, `external_body`, axiom, or trusted implementation wrapper is introduced.

`lemma_cluster_results` concerns a completed prefix in consensus order, not
arrival order. `lemma_final_state` interprets selected final-version copies
across workers. Completion must supply every final live object. It is not a
claim that every worker's one-slot store equals the global final state; stale
copies may remain elsewhere. Fetch handlers do not add execution records, so
they are stutter steps for that abstract history, while changing replica state.

These are model proofs. Rust handlers, registration, networking, and the store
are still under `distributed/unverified`. The missing implementation refinement
must connect actual events and snapshots to these predicates. In particular:

- Genesis and execution must establish facts; imports must inherit facts from
  prior sends. Authentication alone is not a value proof.
- The coordinator's assigned versions must equal the access-count function.
- Actual callback behavior and reads must satisfy the existing task contract.
- A no-overflow bound must connect mathematical versions to Rust's `u64`.
- Local exclusivity must prevent competing writers from replacing a required
  version before it is checked if **every pre-execution check must succeed**.
  A pending-import map alone does not establish that invariant.
- Completion needs correct routing, unique dispatch, adequate notification
  discipline, transport/worker progress, and failures handled by an explicit
  recovery design. Arbitrary hints and lossy links allow incomplete executions.

## Next implementation refinement

Reuse the single-host authority/permission boundary for real transaction writes.
Give each local object slot one write authority, and establish which successor
owns it at dispatch. An import needs the local authority as well as its immutable
remote value fact. Relate each concrete map removal and commit to that authority
under the same synchronization boundary. Prove input-slot stability until the
checked snapshot is captured, then use `lemma_checked_inputs` and
`lemma_execute`. Do not replace this exclusivity obligation with an assumption
that a fired notification implies the expected version is still stored.

The current successful-result proof deliberately tolerates failed checks. The
stronger no-failure/completion theorem is separate, substantial work; it is not
claimed by these PRs.
