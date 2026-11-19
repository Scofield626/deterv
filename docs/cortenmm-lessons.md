# Lessons from CortenMM

CortenMM (SOSP '25, [paper](https://zhou-diyu.github.io/files/cortenmm-sosp25.pdf)) is the memory manager of the Asterinas kernel.
It verifies in Verus the code that locks and edits page tables.
This note records how its proof is layered (the paper's Fig. 10 and §5), how the code implements each layer, what the code leaves open, and what deterv should take from it.

Sources: the artifact [TELOS-syslab/CortenMM-Artifact](https://github.com/TELOS-syslab/CortenMM-Artifact) at `604592d` (12 November 2025), and upstream [asterinas/vostd](https://github.com/asterinas/vostd) at `2f0e256`.
Paths are relative to the artifact's `verification/` directory unless they start with a deterv directory, `cortenmm-rw/` (the artifact's kernel), or `ostd/` (vostd).
We read the code but did not run the proofs, which need a patched Verus and Rust 1.88.

**In short:** CortenMM splits its proof at the transactional interface.
Locking a range gets a concurrency proof: a protocol state machine refines a spec with only `lock`, `unlock`, and `no_op`, whose invariant says that locked subtrees of different cores are disjoint.
The operations on a locked range get sequential proofs, which use what the lock returns: the cursor's protocol state and each locked page's tokens and entry permissions.
Both lock protocols (readers-writer and RCU) refine the same small spec.
deterv should adopt one small top machine for its backends, a composed refinement theorem, one interface step that hands the executor's proof its token, and stale copies modelled as ghost state.
It should not copy the separate verification port of the code, per-variant copies of specs and proofs, or trusted items left out of the architecture figure.

## 1. The architecture in Fig. 10

| Layer in Fig. 10 | Claim | Artifact |
|---|---|---|
| Atomic Spec | Atomicity of locking a range: until a core unlocks, no other core locks an ancestor or descendant of its node | `lock-protocol-rw/src/spec/rw/atomic.rs` (179 lines) |
| Atomic Tree Spec, rw and adv | Write-locked pages of different cores are not ancestor and descendant | `lock-protocol-{rw,rcu}/src/spec/{rw,rcu}/tree.rs` (1,132 and 1,032), `tree_refines_atomic.rs` beside each |
| WF Spec, WF Tree Spec | The page table, and each locked subtree, is a well-formed tree | no separate module (§3) |
| `AddrSpace::lock`/`unlock` | Code refinement of the Atomic Tree Spec | `lock_range`, `unlock_range` in `lock-protocol-*/src/mm/page_table/cursor/locking.rs`; the page lock in `.../node/rwlock/mod.rs` and `.../node/spinlock/` |
| `RCursor` operations | Code refinement of the WF Tree Spec | `Cursor::query`, `CursorMut::map`, `CursorMut::take_next` in `lock-protocol-*/src/mm/page_table/cursor/mod.rs` |
| Trusted | Readers-writer lock, RCU, spinlock, and page allocator specs; hardware; the rest of the OS | |

Both Atomic Tree Specs refine the Atomic Spec and the WF Spec.
In code, global well-formedness is an invariant of the tree machine: a node exists if and only if its parent's entry for it is alive (`inv_node_pte_relation`).
*PT page tokens* link the Atomic Tree Specs to the WF Tree Spec: `lock_write` returns a guard holding the page's `NodeToken`, `PteArrayToken`, and entry permissions, and `unlock_write` takes them back.

Table 4 of the paper counts 4,868 spec, 4,279 proof, and 1,769 implementation lines (5.2:1), eight person-months, and under 20 seconds to verify.
The locking model alone is 2,023 spec and 2,018 proof lines with no implementation.
The artifact has since grown to 31,246 lines in four crates.

## 2. How the code implements each layer

**P1. The top spec is tiny, and the claim is its invariant.**
`AtomicSpec` has one field of interest, `cursors: Map<CpuId, Void | Locked(nid)>`, and three transitions: `lock` (requires the CPU to be `Void` and `all_non_overlapping(nid)`), `unlock`, and `no_op`.
`inv_non_overlapping` is inductive with empty proofs.
`lemma_mutual_exclusion` (Fig. 11) restates it over an explicit trace of states and steps.

**P2. The protocol machine refines it, and most steps stutter.**
`TreeSpec` is a tokenized machine with sharded maps `nodes`, `pte_arrays`, `reader_counts`, and `cursors`.
`interp` maps `ReadLocking(path)` to `Void` and `WriteLocked(path)` to `Locked(path.last())`.
In `next_refines_next`, eight of the ten transitions map to `no_op`; only `write_lock` and `write_unlock` map to `lock` and `unlock`.
The RCU machine maps `Locking(rt, next)` to `Void` and `Locked(rt)` to `Locked(rt)`.

**P3. A lock stores the protocol tokens with the memory they describe.**
Each page's `PageTablePageRwLock` protects `(NodeToken, PteArrayToken, PageTableEntryPerms)`, where the last is the points-to of the 512 entries.
Its predicate `RwInternalPred` requires the node token to be `WriteUnLocked` and the entries to agree with the token's array state: entry `i` points to a child page if and only if the state says `Alive` (`relate_pte_state`).
A write guard thus owns the entries and the protocol's view of them, and `RwInternalPred` says they agree.

**P4. A physical counter and its ghost counterpart share one atomic invariant.**
`real_rc: AtomicU64<_, (RwRealRcToken, RcToken), _>` requires the atomic's value to equal both the lock's reader count and `TreeSpec`'s `reader_counts[nid]`.
`lock_write` fires `TreeSpec::write_lock` inside `atomic_with_ghost!(&self.real_rc => no_op(); ...)`, a no-op atomic access that opens the `real_rc` invariant.

**P5. The cursor carries the protocol state as a tracked argument.**
`LockProtocolModel { cpu, token, inst }` holds the core's cursor token and goes through `lock_write` and `unlock_write` as `Tracked`.
`map` and `take_next` require `m.state() is WriteLocked` and `m.sub_tree_rt()` to be the cursor's top guard.
The functional proof sees this model and the guards' entry permissions, and nothing of reader counts.

**P6. Tree identity is arithmetic.**
A `NodeId` is the node's preorder index in the complete 512-ary tree (`common/src/spec/node_helper.rs`).
The subtree of `nid` is the interval `[nid, nid + sub_tree_size(nid))`, so `in_subtree_range` is a range check.
The RCU protocol locks a subtree in preorder.
Its cursor state `Locking(rt, next)` says that nodes `[rt, next)` are locked, and `protocol_lock_skip` jumps an absent child's subtree to `next_outside_subtree`.
Two cursors do not overlap when two integer intervals are disjoint.

**P7. RCU staleness is ghost state.**
`strays: Map<(NodeId, Paddr), bool>` names a page by its tree position and its physical address.
`protocol_deallocate` sets the flag, and an invariant allows at most one page with the flag unset per `NodeId` (`inv_stray_at_most_one_false_per_node`).
The property `stray_is_false` proves that a page behind an alive entry is not stray.
The code reads the flag after locking a page and retries if it is set (`try_traverse_and_lock_subtree_root`).

## 3. What the artifact leaves open

- **No WF Tree Spec.** `common/src/exec.rs` imports `crate::spec::sub_pt`, but `common/src/lib.rs` does not compile `exec`, and no `sub_pt` exists. Subtree well-formedness lives in `Cursor::wf` and `PageTableEntryPerms::wf`.
- **Partial functional postconditions.** The rw `map` ensures well-formedness, unchanged constant fields, and an advanced address. The RCU `map` also ensures that the leaf entry holds the item's physical address (`new_item_relate`), and gives the returned item no postcondition (`// TODO: Post condition of res.0`).
- **Trusted items.** The atomic, tree, and refinement files have no `admit` or `assume`, but they use lemmas from `common/src/spec/node_helper.rs`, which has 5 `admit()`. The four crates have 45 `admit()`, 5 `assume(`, 77 `external_body` (4 in the uncompiled `common/src/exec.rs`), and 4 `assume_specification`.
- **No composed theorem.** `init_refines_init`, `next_refines_next`, and `lemma_mutual_exclusion` are separate lemmas, and nothing calls the refinement lemmas. `next_refines_next` also assumes the top invariant of `interp(pre)`. The reader must chain the three lemmas and the token instance to obtain mutual exclusion.
- **Safety only.** The lock loops carry `#[verifier::exec_allows_no_decreases_clause]`; no property says that locking returns.
- **A port, not the kernel** (§5.3). The proven code is a Verus copy, matched to the kernel by hand. The kernel's page lock is `BravoPfqRwLock`, a BRAVO lock over a phase-fair queue lock whose writers queue on an MCS lock (`cortenmm-rw/ostd/src/mm/page_table/node/`). The copy uses vstd's readers-writer lock machine plus `real_rc`, and its reader path retries on a `real_rc` overflow that a comment calls "unnecessary".
- **Upstream has the functional column.** vostd verifies OSTD itself (`ostd/src` beside `ostd/specs`). Its page table has a functional view, a set of mappings, and `map` ensures `new_view == old_view.map_spec(..)`. Its `lock_range` ends in `assume`s, with the comment: "the details of the locking mechanism being admitted here are superseded by the CortenMM version. They should be merged, first at the spec level, then the code." Its page-table code still has 21 `external_body` and 3 `assume`. The locking column is proved in the artifact and the functional column upstream; no single proof contains both.

## 4. The same layers in deterv

| CortenMM | deterv today |
|---|---|
| Atomic Spec | `DeterministicRuntime::finish`: results and final state equal sequential execution in log order (`framework/spec/runtime.rs`) |
| Atomic Tree Spec | `ObjectVersion` (`framework/gsm.rs`), one instance per object, and `AuthorityProtocol` (`verified_rt/authority_protocol.rs`), one per (object, version) |
| PT page tokens | `Permit`: one object's exclusive permit at one version (`framework/permissions.rs`) |
| Lock storing tokens with memory | `AuthorityCell` storing the `Permit`, with a verified atomic ready bit |
| `RCursor` sequential proof | `lemma_task_value_refinement`, `lemma_serial_values` |
| rw and adv refining one Atomic Spec | `verified_rt` and `verified_optimistic_rt` implementing `DeterministicRuntime`; deterrt's `LocalVdp` and `RemoteVdp` implementing `VersionedDependencyPassing` |
| Trusted lock and RCU specs | Tokio notification, the worker pool, and, for Remora, the network |

deterv proves no refinement between state machines.
Its top claim is a contract on an executable function, proved from a ghost history.
The steps below apply when deterrt, or the Remora backend, gets a proof.

## 5. What deterv should adopt

**D1. One small top machine for both backends.**
State deterrt's safety claim as a VerusSync machine with a few transitions, whose invariant is the claim, for example one holding the initial state, the planner's log, and the log prefixes each worker knows.
Give the local and remote backends each a protocol machine that refines it through `interp`, with fetch, deliver, and transfer steps mapped to `no_op`.
Keep one copy of the top machine.

**D2. Compose the refinement into one theorem.**
Prove that `interp` maps every trace of the protocol machine to a trace of the top machine, conclude the claim, and use that lemma in the `DeterministicRuntime` implementation.
`theorems.rs` then stays the single statement of the result.

**D3. Decide where the executor's token comes from, before either backend's proof.**
CortenMM's cursor proofs depend on the lock proof only through what `lock_range` returns.
In `verified_rt` the token is the permit that `AuthorityCell::take_published` returns.
deterrt's `wait` resolves to `()`.
Either a verified `wait` returns a tracked permit, or a store read returns an attested (object, version, value) fact and the VDP needs no safety contract.
Fix this type at the spec level first; vostd's TODO gives the same order for merging its locking with CortenMM's.

**D4. Store what a token is about next to the token.**
When a cell or a remote slot holds the token for (object, version), put the value's permission or the store's view in the same storage, under a predicate that relates them, as `RwInternalPred` does.
Taking the token then yields the value with no separate agreement lemma.

**D5. Model stale copies as ghost state.**
In the Remora port, a duplicate reply that lands after the version check reverts the store's copy of an object; the test `execution_uses_the_checked_values` (`distributed/unverified/proxy/core.rs`) checks only that execution still uses the checked inputs.
Key received copies by (object, version), as `strays` keys pages by (`NodeId`, `Paddr`), and keep at most one live version per object at a store as an invariant.
Check the received version against the ghost map after the read, as CortenMM reads the stray flag after locking and retries.

**D6. Choose ghost identities that make relations arithmetic.**
Preorder `NodeId`s turn ancestry into range checks.
deterv's versions already count accesses.
In deterrt's model, record a known log prefix by its length in one ghost log, so "attested by a prefix" is an inequality and not a relation between sequences.

## 6. What deterv should not copy

**X1. A separate port for verification.**
CortenMM's proven lock differs from the kernel's, and it adds a counter and a loop for the proof.
deterv's verified runtimes are the runtimes; deterrt should become verified code, not gain a Verus copy.

**X2. Per-variant copies of specs and proofs.**
Fig. 10 shows one Atomic Spec and one `RCursor`; the code has one of each per lock protocol.
`rw/atomic.rs` and `rcu/atomic.rs` differ only in an import, `contains_key` versus `dom().contains`, and two type annotations; `frame/meta/mod.rs` is copied whole.
The cursor proofs are 2,020 lines for rw and 5,782 for RCU, and the RCU `map` also takes and returns a `SubTreeForgotGuard`.
A reviewer must diff files to learn that both variants prove the same claim.

**X3. Trusted items the architecture figure leaves out.**
deterv lists its trusted items in [verus-tcb.md](verus-tcb.md) and counts them with `scripts/verus-line-count.sh`; keep doing so for each new layer, and mark them in any figure of the proof.
