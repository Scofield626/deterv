# Verification testing design

Status: the initial Proofcheck runner is implemented; automatic discovery and broader campaigns remain proposed.
Proofcheck tests whether Verus rejects meaningful changes to implementations and the contracts between modules.
The [Proofcheck guide](../tools/proofcheck/README.md) defines the executable interface, case schema, artifact layout, and campaign commands.

## Problem

A successful proof establishes the written specification under its assumptions, not that the specification captures every intended behavior.
For example, a runtime can prove version advancement without requiring evidence that the storage implementation applied the task's writes.
It can also validate a read set without proving that it belongs to the accepted writes and result.
The existing [mutation script](https://github.com/Scofield626/deterv/blob/bcafee328c1d625811ff5b6eb661954df1702b7f/scripts/verus-mutation-tests.sh) and [negative caller tests](https://github.com/Scofield626/deterv/blob/bcafee328c1d625811ff5b6eb661954df1702b7f/scripts/verus-negative-tests.sh) check selected failures through reviewed recipes.
Proofcheck adds strict classification and retained evidence; later discovery must preserve those regressions.

## Goals and limits

The tool tests implementation changes, caller dependence on contracts, and rejection of invalid identities, permissions, and callback preconditions.
It must retain reproducible evidence, distinguish detection from tool failure, and reproduce selected historical gaps before and after their fixes.
It does not prove specification completeness, verifier soundness, absence of all bugs, final-value equality, or eventual completion.
Those claims retain the boundaries in [task semantics](https://github.com/Scofield626/deterv/blob/bcafee328c1d625811ff5b6eb661954df1702b7f/docs/task-semantics.md) and the [trusted-code inventory](https://github.com/Scofield626/deterv/blob/bcafee328c1d625811ff5b6eb661954df1702b7f/docs/verus-tcb.md).
Never repair a failing experiment by weakening its judging property or adding trusted assumptions.

## Existing tools and reuse

`verus-spec-check` generates concrete contract tests using property testing, fuzzing, and Kani; its mutation coverage checks modified bodies with Proptest.
See its [usage guide](https://github.com/verus-lang/verus-spec-check/blob/44cde1b910571a7c0fb5a20a01d0eb88d15ef446/USAGE.md) and [mutation runner](https://github.com/verus-lang/verus-spec-check/blob/44cde1b910571a7c0fb5a20a01d0eb88d15ef446/source/expand/src/cov_mutate_emit.rs).
Proofcheck instead reruns Verus over modified source and its callers, using pinned repository commands without a compiler fork.
For later automatic edits, evaluate its [mutation crate](https://github.com/verus-lang/verus-spec-check/blob/44cde1b910571a7c0fb5a20a01d0eb88d15ef446/source/mutator/src/lib.rs), which uses `verus_syn` for statement deletion, comparison changes, and return-value replacement.
Test compatibility with the selected Verus version and source forms before integration.
[MutDafny](https://arxiv.org/abs/2511.15403) and [IronSpec](https://github.com/GLaDOS-Michigan/IronSpec) provide precedents for implementation mutation, specification mutation, and sanity checks.
Keep Verus ownership and ghost-state rules in the verification path.

## Properties and independent checks

A property is a reviewed claim, with explicit assumptions and concrete or ghost observations.
A property check is a verified client or executable reference test that states the claim independently of the mutation.

| Property | Required connection |
| --- | --- |
| Execution integrity | Reads, ordered writes, result, and task identity belong to one callback execution. |
| Read phase | An attempt's prefix comes from its read ticket; commits wait for active tickets. |
| Application | Application evidence names the correct store, run, task, ordered writes, and input permits. |
| Completion | Every input task has accepted completion evidence, including tasks with no accesses. |
| Version refinement | Retained final versions agree with the sequential accepted-access log. |

Freeze and hash property checks, reference specifications, and their transitive definitions; protecting only a theorem's text cannot protect predicates it calls.
Include verified caller assertions where claims cross public interfaces.
Review properties independently: checks sharing a weak contract can share its blind spot.
Use concrete sequential comparisons where applicable and construct valid states through ordinary initialization and lifecycle operations, not assumed token states.

## Experiment campaigns

### Implementation mutation

Change executable behavior while keeping contracts and proof annotations fixed.
Operators remove effects, change conditions or arguments, or reuse earlier results; runtime recipes discard reads or retain stale retry writes.
Run the affected implementation and protected checks, recording the failed obligation and location.
A local assertion failure does not by itself establish an end-to-end dependency.
Treat multiple edits needed for one well-typed mutation as a reviewed recipe; they must not weaken the judging property.

### Contract weakening

Keep executable behavior unchanged and remove one postcondition conjunct at a time, checking the callee and affected callers.
Failure inside the callee alone does not establish that callers need the removed guarantee.
If direct editing obscures the boundary, use a verified wrapper with the same preconditions and return type but a weaker postcondition.
Keep its body opaque to callers and report guarantees inherent in its return type as a limitation.
For example, a commit wrapper can promise version advancement without application; a caller requiring application evidence should then fail.
If it verifies, inspect alternative guarantees and whether the public property mentions application.
Later operators for nested predicates must establish the direction of weakening or report it unknown.
Keep precondition strengthening separate because it changes the admitted callers.

### Invalid callers

Violate one interface requirement while preserving the remaining setup: for example, foreign run identity, stale prefix, evidence reuse, or an unmet callback precondition.
Pair each negative caller with a valid caller under the same toolchain and configuration.
Use Verus to check tracked ownership directly, without inventing runtime representations of arbitrary ghost tokens.

### Vacuity and trust checks

Insert `assert(false)` at points expected to be reachable; successful verification can indicate contradictory assumptions or an unreachable path.
Investigate with valid callers and concrete successful executions; intentional unreachability is not a bug, and failure to prove `false` does not prove consistency.
Record relevant trusted functions and assumptions.
Changes inside `external_body` can leave verification unaffected by design; use executable tests where possible and identify untested boundaries otherwise.
Unsupported ghost constructs or failed contract translation must not count as successful tests.

## Runner architecture

The initial runner uses Python 3.12, the standard library, and explicit TOML recipes.
It captures an immutable Git revision, verifies the baseline, applies isolated mutations, runs bounded commands, and retains classified results.
Every mutation starts from the same baseline; the developer's checkout remains untouched.
Repository adapters must invoke the intended source and record crate roots, features, flags, and filters; excluded targets cannot count as verified.
Structured diagnostics must match the pinned Verus version; ambiguous results are inconclusive, and any future text parser needs versioned tests.
Kill the entire child process group on timeout and retain partial logs.
A future Rust helper using compatible `verus_syn` can discover and edit source without adding a solver or changing production APIs.
Future working-tree snapshots must retain selected modified and untracked inputs with hashes.
Future result caches must match source, mutation, properties, toolchain, flags, and applicable seeds; bound concurrent verifier processes.

### Case definition

The [standalone cases](../tools/proofcheck/examples/cases.toml) demonstrate the schema documented in the guide.
Edits must change exactly one match, preserve protected files, and use unique case IDs and known configuration fields.
The suite author must enumerate property definitions and their dependencies; automatic dependency discovery and a richer recipe registry remain future work.
An absent target is a broken case, not a skipped success.

### Result classification

| Outcome | Meaning |
| --- | --- |
| Proof rejected | Verus reports a proof obligation failure at the expected primary source span. |
| Ownership rejected | The intended misuse fails a recognized ownership check at the expected primary source span. |
| Survived | The selected verification succeeds after the intended mutation. |
| Invalid experiment | The edit misses its target, breaks syntax, or causes an unrelated build failure. |
| Inconclusive | A timeout, crash, unsupported construct, or ambiguous result prevents classification. |
| Baseline failed | The unchanged source or control fails; do not judge mutations against it. |

A nonzero exit code alone never establishes detection; ownership rejection counts only for the intended misuse.
Keep proof outcomes separate from concrete tests; a runtime mismatch plus verification suggests a specification gap only when the input meets the property's assumptions.
Artifacts retain source identity, property, campaign, patch, commands, versions, diagnostics, baseline result, and elapsed time; process records support manual replay.
Future concrete tests must retain inputs, seeds, bounds, outputs, and controlled schedules, marking uncontrolled concurrency replay as potentially nondeterministic.
Future survivor reviews must record reasons such as equivalent behavior, alternative guarantee, intended omission, or confirmed gap, and expire when relevant source or properties change.

## Historical benchmark and acceptance criteria

Treat PR67 and PR68–70 as separate histories unless an integration revision is explicitly verified; pin full commit IDs for benchmarks.
PR68 adds supporting contracts, not a fixed runtime for every optimistic case.

| Source of case | Initial experiment |
| --- | --- |
| [PR67](https://github.com/Scofield626/deterv/pull/67) | Omit application, expose only version guarantees, substitute task identity, or reuse application evidence. |
| [PR68](https://github.com/Scofield626/deterv/pull/68) | Exercise phase contracts with active or relabeled read tickets. |
| [PR69](https://github.com/Scofield626/deterv/pull/69) | Discard reads, retain stale retry fields, or bypass callback preconditions. |
| [PR70](https://github.com/Scofield626/deterv/pull/70) | Omit accepted completion evidence or weaken the public success contract. |

Verify both unchanged baselines with pinned toolchains, then apply semantically matching recipes and record source adaptations.
The before case must reproduce the reviewed survivor; the first applicable fixed revision must reject it at the intended boundary.
If an interface did not exist before the fix, retain a post-fix regression instead of fabricating a before result.
Acceptance requires reproducing selected historical cases and preserving existing mutation and negative-test results.
Runner tests must cover malformed or missing edits, unrelated errors, wrong failure locations, timeouts, crashes, equivalent survivors, and successful runs.
Check property preservation and replay representative outcomes from retained artifacts.

## Concrete testing and interpretation

Connect `verus-spec-check` through a separate adapter for supported executable contracts and use sequential reference tests for runtime results and shared store state.
Generate small cases with overlapping accesses, branch-dependent reads, absent objects, duplicate write keys, and tasks with no accesses.
Keep reference checks independent of the mutated implementation and ghost bookkeeping.
Passing samples establish neither equivalence nor absence of counterexamples; report explored bounds or budgets.
For example, always returning an error can satisfy correctness-on-success while failing a separate eventual-completion claim.
A caller surviving contract weakening may obtain the guarantee elsewhere; observed sensitivity is not a complete logical dependency graph.
Avoid coverage percentages that mix proof failures, compiler failures, unsupported cases, and unreviewed survivors.

## Delivery and CI

1. Add the isolated runner, classification, and replay tests.
1. Migrate recipes and establish historical benchmarks without changing their semantic intent.
1. Add contract weakening and verified clients for application, execution integrity, and completion.
1. Add syntax-based discovery and the concrete-test adapter.
1. Add selected vacuity checks and broader periodic exploration after earlier campaigns stabilize.

CI runs Python tests and the standalone Verus campaign; runtime and historical campaigns are explicit commands until later CI integration.
Fail when expected rejection becomes survival, a target disappears, or an experiment cannot complete reliably.
Run generated campaigns separately and review new survivors before promoting mandatory regressions.
Keep each implementation PR below 500 added and deleted lines against its immediate parent.
Agents can propose recipes and explain survivors; execution, classification, and artifact retention must work without an agent's judgment.
Human review remains responsible for intended properties and permitted surviving behavior.

## Initial release

The standalone suite covers implementation mutation, contract weakening, an equivalent survivor, and a vacuity probe.
Six runtime mutations target the separate `verus` history; two historical cases reproduce discarded reads and stale retry writes on pinned PR66 source.
The tool lives on `main`; automatic mutation generation, concrete reference evaluation, and proof-dependency inference remain future stages.
