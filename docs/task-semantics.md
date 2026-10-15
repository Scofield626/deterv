# Access and task contract

In the pessimistic runtime, each task declares one **access set**.
Dependency tracking treats every object in that set identically, regardless of whether the task reads or writes it.
As in the unverified runtime, a task accesses an object at version `v` and
releases its successor at version `v + 1`. There is no separate epoch counter
or read/write dependency mode.

The worker acquires permits for the entire access set before invoking the body,
applies its returned updates, advances each object's version, and publishes
successor permits. The returned write vector specifies the store updates; it
does not define another dependency set. Every updated key must belong to the
access set, but the task need not update every accessed object.

`TaskStore::read` rejects undeclared reads. The worker validates returned write
keys before entering `commit_effects`; that boundary independently
requires every written key to have a permit. Invalid accesses panic before the
offending read or write. This is a safety guarantee, not recovery or liveness:
successors of a failed task may remain blocked.

Invocation of the task body is verified and requires the closure's precondition for any
borrowed task facade. This invocation condition does not prove determinism.
The final-value semantic argument requires all of the following assumptions about tasks and shared store state, beyond the checked version protocol:

- Runs use the same initial map, ordered task list, and immutable task inputs.
  All tasks in one run access the same shared store state; another run must not mutate it.
- Each task is a deterministic function of its immutable inputs and the values
  of objects in its declared access set. Missing objects are represented by
  `None`; defaults must be deterministic and identical in both executions.
- Bodies access shared store state only through their supplied facade and returned effects.
  Access through captured references or other store handles, external writers, nondeterministic I/O, clocks, and randomness are excluded.
  The application must keep direct access to shared store state private and audit captures; Rust closure types alone cannot establish this no-bypass assumption.
- `CommitStore::store_read` faithfully returns the current value from shared store state, and `CommitStore::store_apply` applies the supplied writes in vector order, leaving all other keys unchanged.
  Duplicate keys therefore have last-write-wins semantics.
  The local `StoreWitness` intentionally promises values only for keys appearing once; it is not a whole-store snapshot.
- Successful completion includes application and successor publication, including
  tasks with empty access sets. Panicked or incomplete runs have no final-value
  conclusion.

## Deterministic task assumption

For a fixed task and immutable inputs, equal declared input values produce equal results and ordered writes.
Write this as `E_t(I) = (result, writes)`, where `I` maps each declared object to its value or `None` when absent.
For any two successful invocations of task `t`, `I1 = I2` implies `E_t(I1) = E_t(I2)`.
Equality of `writes` means equality of the ordered vectors, including duplicate keys.
Defaults for absent objects are part of the fixed task behavior.

This is an assumption about task behavior; Verus checks invocation of the task body but does not prove this equation for arbitrary closures.
It does not assert that concurrent execution supplies the reference input values.
The argument below derives that correspondence from predecessor ordering under the separate no-bypass and faithful-storage assumptions.
Faithful storage applies equal write vectors in the same order and preserves objects outside those writes.

## Conditional value determinism

`VdcState::finish` proves that final versions and completed-task IDs match
`sequential_execution` for the controller's registration log. Store values are
outside that checked theorem. Under the assumptions above, the following
induction in log order establishes final-value equality outside Verus.

For each task and each declared object, its permit comes from the last earlier
accessor, after that accessor applies its effects, or protects the initial value
if there is no earlier accessor. By induction, this is the sequential reference
value; intervening tasks do not access the object. The task holds all its permits
through its body and application. Earlier-acquired objects remain stable while
it waits for the rest, and the footprint/no-bypass assumptions exclude other
accesses. Its reads therefore match the reference execution. Deterministic bodies
produce equal results and write vectors; faithful, ordered application produces
equal values, including last-write-wins for duplicate keys. Read-only accesses
preserve values while advancing versions.

After successful completion of every task, each object's last accessor leaves
its reference final value. Untouched objects retain their initial values by the
store's frame contract. Thus successful runs with the same initial map, task log,
and immutable inputs have equal final maps. Empty-footprint tasks leave the map
unchanged but still require successful completion.

Physical writes are not an atomic batch.
Compliant tasks cannot observe partial application because the worker holds all permits until after application.
This argument neither assumes a live store equal to a sequential prefix nor establishes general linearizability.
Equal final access counts alone are insufficient.
`StoreWitness` records the store identity, task ID, exact ordered writes, and the permits borrowed during application.
`CommittedEffects` binds that witness to the advanced permits; release requires a match with the caller's intended store, task, and writes.
The pessimistic worker checks this match before publishing successors, then consumes the witness to create an opaque `TaskCompletion`.
The optimistic coordinator checks it before restoring permits.
Its completion evidence retains one application witness per committed task, matching that task's ordered writes and access set.
Empty-access tasks also require application evidence.
The pessimistic runtime shares one VDC across its tasks and allocates task IDs from that controller.
The optimistic coordinator uses the input index as the task ID and keeps application evidence local to one epoch.
Mutation checks reject omitted, substituted, or late application and reject callers that rely only on the version contract.
The implementation of reads and writes to shared store state remains trusted.
The separate Tokio runtime has no machine-checked refinement to this verified runtime.

## Optimistic epochs

The optimistic runtime records dynamic reads through `ReadView::get` instead of requiring a declared access set.
Its callbacks must support repeated execution, both at epoch start and after earlier transactions commit.
Verus checks callback preconditions, preserves the complete callback output in execution evidence, and checks validation before commit.
Each read records a private observation of its object and version.
Storage implements the verified `VersionedCommitStore` trait.
Its mutations require `&mut self`; ordinary `CommitStore` retains its shared-write interface for the pessimistic runtime.
The reference `VersionedStore<V>` stores copyable values and their versions in one map.
Its initialization, reset, reads, writes, and version increments are verified against vstd collection specifications.
It keeps only the current value and version for each object; historical values are unnecessary.
`read_versioned` returns the value and version from the same storage observation, including absent objects.
`version` supplies the current version for validation without requiring a value copy.
`commit_versioned` applies the ordered writes and advances each distinct accessed object once.
`reset_versions` proves that each epoch starts at `INITIAL_VERSION` while preserving values.
The runtime joins all initial speculation before committing and finishes each retry before its commit.
After each join, the coordinator recovers exclusive storage ownership through `Arc::try_unwrap` before committing.
The small adapter for this standard-library operation is trusted; failure returns an error.
This execution order requires neither atomic storage batches nor a runtime read/write lock.
Concurrent committers or overlapping reads and commits would require a stronger storage protocol.
A successful `EpochOutput` exposes task completion and final-version equality with its committed transaction log.
These guarantees include empty-access tasks.

Validation requires each recorded read version to match its permit at commit.
A private `StoreVersions` token records the storage handle and its current version map in ghost state.
Verified storage operations connect concrete version reads and commits to this token.
The coordinator proves that its map equals the versions in the current object permits.
A `Versioned` handle exposes versioned application only, so ordinary `commit_effects` cannot bypass version advancement.
Storage implementations must prove the trait contracts for returned values, version lookup, reset, and commit.
Observations copy version information without owning those permits or preventing later commits.
Validation checks every observation, including repeated reads and absent objects.
An earlier stale read cannot be hidden by a later current read of the same object.
A mismatch rejects that invocation before any of its writes are applied.
The initial invocation may retry once; a mismatched retry returns an error.
Every access advances a permit, so even an earlier read-only transaction causes a retry on a shared read object.
Blind writes do not cause retries because they have no observed read version to validate.

The value argument additionally assumes deterministic callback control flow, faithful storage, stable values, and the same no-bypass restriction as above.
Equal immutable inputs and equal responses to corresponding reads must produce the same next read, result, and ordered writes.
This includes branch-dependent reads, absent objects, and duplicate write keys.
The callback's Verus postcondition is not a proof of this determinism assumption.

Induct on committed transactions in input order.
All initial speculative executions finish before the first commit, so their reads observe epoch-start values under the storage and no-bypass assumptions.
Matching observed and current versions exclude any intervening committed access to each read object.
Under faithful storage and no bypass mutation, each recorded value therefore equals the value at validation.
Induction on the callback's read sequence then gives the same branch choices, reads, result, and writes as sequential execution.
When validation fails, a retry against the committed prefix replaces all speculative reads, writes, and results.
The retry also validates every observation before commit, so the same callback argument applies.
Faithful application of the validated writes extends the sequential prefix, including ordered duplicate writes.
This establishes final-value equality for successful epochs as a written argument, outside Verus.

See the [refinement implementation plan](refinement-plan.md) for the GSM design, implementation stages, and acceptance criteria.
