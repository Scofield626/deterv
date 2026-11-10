# Remora verification with a fixed unverified implementation

**Do not modify unverified code. Keep per-object +1.** These PRs add only a
specification, proofs, proof tests, verification wiring, and this design note.
The handlers, scheduler, store, networking, and `unverified_rt` remain unchanged.

## Stable facts

G is a fixed consensus log. An object's version is the genesis version plus its
access count in G. `value(G, object, version)` is its sequential value at any
prefix carrying that version. `lemma_same_version` proves the choice of prefix
irrelevant: unchanged access count means no intervening write to the object.
`known_version` excludes labels that never occur in G.

A fact identifies an object by the wire-map key and carries its version/value.
Export filters the store snapshot by requested version. Import unconditionally
replaces a slot, matching the existing handler. Replacing a fact with another
fact preserves `store_inv`, even when the incoming version is older.

Checked input snapshots give the key composition step. Each value is copied
once and compared to the primary's assigned version; later slot writes cannot
alter that snapshot. The snapshot can contain values collected at different
physical times: each one independently names the correct sequential input.
Task semantics then produce facts at each input's version +1.

Signals and owner hints are absent from this value proof. They can affect
whether a transaction executes. They cannot justify using a different version.
Transport must preserve provenance; TCP and deserialization do not themselves
prove value correctness or authenticity.

## What is proved

| Component | Property |
| --- | --- |
| `spec.rs`, `proof.rs` | Version/value uniqueness; exact-version export; unconditional import preserves facts; checked inputs agree with the sequential prefix; execution produces facts; completed-prefix results refine sequential execution |
| `boundaries.rs` | Repeating an import without an intervening write is idempotent; sent-fact closure; receive preservation assuming prior-send provenance; final-state projection |
| Proof tests | Concrete nonempty log, live/absent final objects, rejection of unproven replies, unchecked versions, unknown labels, monotonic-import claims, and incomplete final-state coverage |

Run `scripts/verus-check.sh` and `scripts/verus-negative-tests.sh` with the pinned
Verus toolchain. No new `assume`, `admit`, axiom, `external_body`, or trusted
implementation wrapper is introduced.

`lemma_cluster_results` concerns a completed prefix sorted by consensus index,
not result arrival order. `lemma_final_state` selects copies at the final
versions across workers and requires coverage of every final live object.
Stale replicas may remain. Neither theorem says that every worker's physical
store equals the sequential final state. Fetch does not add transaction records,
so it stutters in that abstract execution history while changing replica state.

## Facts do not establish write permits

The existing reply handler has no pending-import guard. A late reply can replace
version 5 with version 3. Both may be correct facts, yet a consumer expecting 5
can now fail its version check. The proof tests include this counterexample and
reject a monotonic-store conclusion. Repeating a reply after an intervening
write is therefore not an idempotent operation on the concrete store.

The brief's one-shot import permits are not present in the fixed implementation.
We do not insert a pending map, suppress signals, add version guards, or silently
model those proposed changes as existing behavior. A ghost permission proof
must explain why competing writes cannot occur in the admitted traces; it
cannot remove executable behavior by assumption without stating that boundary.

## Remaining implementation correspondence

These are model proofs, not verified Rust handlers. Connecting the unchanged
implementation to the model still requires:

- Genesis facts, actual task-output contracts, and receive provenance.
- Coordinator assignments equal to the access-count version function.
- Actual checked snapshots linked to the model's input maps and read sets.
- A no-overflow bound connecting mathematical versions to `u64` arithmetic.
- A local exclusivity invariant if every `pre_execute_check` must succeed.
- Completion and coverage of final-version copies, under explicit dispatch,
  routing, notification, transport, worker-fairness, and recovery assumptions.

The single-host authority/permission design is the place to attempt the local
exclusivity proof. Account for each real writer, each import, and each export
consumer of a notification; preserve authority until the checked input snapshot
is captured. A notification firing is not evidence that the version remains in
the slot. If the unchanged implementation admits a conflicting trace, record
that limitation rather than changing the unverified code or admitting a lemma.

The delivered theorem covers successful results under fact and task contracts.
No-failure and unconditional completion are stronger obligations and remain open.
