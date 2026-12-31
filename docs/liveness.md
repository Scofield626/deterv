# Commit-point liveness

For a finite log, both runtimes prove that every task eventually applies its effects under explicit local progress assumptions.
For pessimistic execution the commit point is `commit_effects`. For optimistic execution it is `commit_writes` into the epoch-local store.
A read-only task still reaches its commit point.

The two `Runtime::lemma_commits` proofs can be used before calling `finish`.
The [join theorem](verus-tcb.md#liveness) separately covers completion of the pool jobs.
An optimistic pool job can finish speculating while its transaction still awaits validation.

## Shared proof

[The model](../framework/spec/liveness.rs) records each milestone by its first occurrence on an unbounded sequence of steps.
`None` represents an event that never happens. Once a milestone is reached, it stays reached.
`leads_to(p, q)` says that whenever `p` holds at step `s`, some step at or after `s` has reached `q`.
For a persistent milestone, the later of `s` and the occurrence of `q` is such a step.

[The shared proof](../framework/proof/liveness.rs) needs two facts.

1. Every commit dependency points to an earlier log position.
2. Once all dependencies of a task have committed, the task eventually commits.

Induction finds a step with the whole prefix committed. At that step the next transaction is unblocked, so the second fact extends the prefix.
Independent later commits may already have occurred. An empty log is complete at step zero.

## Pessimistic execution

[The proof](../verified/pes/commit_progress.rs) uses the access order from each joinable worker's task specification.
The [controller](../verified/pes/vdc/cells.rs) binds the predecessor cells to the registered object versions and instance IDs.
The first accessor receives its permit directly. Every other input comes from the last earlier accessor of that object.

Starting at the producer's commit, the proof follows the reverse publication loop to the signal for that exact cell.
A consumer can arrive before or after publication. Delivery and polling allow a take, and induction over the reverse acquisition loop reaches the worker's callback and commit.
The existing [one-shot protocol](../verified/pes/authority_cell.rs) and [publication receipts](../verified/pes/task/completion.rs) check ownership and signal identity in the executable code.

## Optimistic execution

[The proof](../verified/opt/commit_progress.rs) covers a sealed epoch, including a partial epoch sealed by `finish`.
The caller must eventually seal the epoch. The runtime has no timeout.
Workers speculate independently. The validator joins one worker, validates its reads and commits before joining the next.
If an earlier commit wrote an object the task read, the validator reruns that task against the committed prefix. No other commit can race with the retry.

The progress proof and [speculation contract](../verified/opt/speculation/mod.rs) share the retry budget.
The [validator](../verified/opt/validator.rs) proves that a successful epoch of size `n` uses one or two attempts per job and at most `2n` total, counting discarded speculation.
This bound counts calls through `speculate`. The trusted `invoke_task` adapter calls the task once per attempt.
[Runtime counters](../tests/verified/opt.rs) check this correspondence.

## Assumptions and checks

Each `Run::admissible` combines environment assumptions with progress rules for individual worker or validator steps.
Workers and the coordinator keep running, wakeups reach their waiters, joins deliver their results, and task and storage calls return successfully.
Every enabled segment, including each publication, acquisition, validation, retry and commit, runs to its next milestone.
Verus proves how these local rules compose. The correspondence between Rust schedules and these rules remains an assumption.
The model tracks occurrence and gives no guarantee about exact timestamps or elapsed time.
Failure recovery, detached workers and the unverified runtimes are outside the theorem.

Run `scripts/verus-check.sh` for the proofs and `scripts/verus-test.sh` for the complete suite.
The [contract checks](../tests/contracts/commit_progress.rs) include delayed delivery, multiple predecessors, a stale retry and a stalled run.
The [mutation tests](../tests/mutations/) exercise missing signals, wrong publication order, an empty commit target, an exhausted retry budget and a second retry.
