# Verification testing design

Status: the initial Proofcheck runner is implemented; automatic discovery and broader campaigns remain proposed.

Proofcheck tests whether Verus rejects meaningful changes to implementations and the contracts between modules.
Use the failures investigated in PR67–70 as the initial benchmark.
Combine these experiments with concrete tests from `verus-spec-check` and the runtime's sequential reference tests.
The tool should make verification gaps reproducible and prevent known gaps from returning.

## Problem

A successful proof establishes the written specification under its assumptions.
It does not establish that the specification captures every intended behavior.
For example, a runtime can prove version advancement while failing to require evidence that the storage implementation applied the task's writes.
An optimistic runtime can also validate a read set without proving that it belongs to the accepted writes and result.

The existing [mutation script](https://github.com/Scofield626/deterv/blob/bcafee328c1d625811ff5b6eb661954df1702b7f/scripts/verus-mutation-tests.sh) and [negative caller tests](https://github.com/Scofield626/deterv/blob/bcafee328c1d625811ff5b6eb661954df1702b7f/scripts/verus-negative-tests.sh) check selected failures.
Their mutations and expected diagnostics are maintained by hand.
The tool separates the experiment runner, mutation definitions, property checks, and result classification.
The initial release uses reviewed recipes; later stages add automatic discovery without replacing existing regressions.

## Goals and limits

The tool must:

- Detect when an implementation change still verifies despite violating a reviewed property.
- Test whether callers require critical guarantees from lower-level contracts.
- Check that interfaces reject invalid identities, permissions, and callback preconditions.
- Preserve a patch, commands, diagnostics, and relevant test inputs for each result.
- Distinguish proof rejection, ownership rejection, invalid experiments, and incomplete runs.
- Reproduce selected historical gaps before their fixes and detect them after their fixes.

The tool does not prove specification completeness, verifier soundness, or the absence of all runtime bugs.
It does not automatically establish final-value equality or eventual completion.
Those claims retain the boundaries described in [task semantics](https://github.com/Scofield626/deterv/blob/bcafee328c1d625811ff5b6eb661954df1702b7f/docs/task-semantics.md) and the [trusted-code inventory](https://github.com/Scofield626/deterv/blob/bcafee328c1d625811ff5b6eb661954df1702b7f/docs/verus-tcb.md).
It must not repair a failing experiment by weakening the property under review or adding trusted assumptions.

## Existing tools and reuse

`verus-spec-check` generates concrete tests for contracts and supports property testing, fuzzing, and Kani.
Its mutation coverage generates modified function bodies and checks them with a Proptest runner.
These capabilities are described in its [usage guide](https://github.com/verus-lang/verus-spec-check/blob/44cde1b910571a7c0fb5a20a01d0eb88d15ef446/USAGE.md) and [mutation runner](https://github.com/verus-lang/verus-spec-check/blob/44cde1b910571a7c0fb5a20a01d0eb88d15ef446/source/expand/src/cov_mutate_emit.rs).

The additional experiment proposed here reruns Verus over modified source and its callers.
In particular, it tests whether a public theorem depends on a guarantee removed from an internal interface.
Keep this runner separate initially so it can use the repository's pinned Verus commands without requiring a compiler fork.

Evaluate reuse of the [existing mutation crate](https://github.com/verus-lang/verus-spec-check/blob/44cde1b910571a7c0fb5a20a01d0eb88d15ef446/source/mutator/src/lib.rs), which uses `verus_syn` syntax trees.
Its operators include statement deletion, comparison changes, and replacement of return values.
Compatibility with the selected Verus version and source forms must be tested before integration.

[MutDafny](https://arxiv.org/abs/2511.15403) supplies a precedent for finding weak specifications through implementation mutations.
[IronSpec](https://github.com/GLaDOS-Michigan/IronSpec) supplies a precedent for specification mutation, specification tests, and sanity checks.
Adopt these experiment patterns while keeping Verus ownership and ghost-state rules in the verification path.

## Properties and independent checks

A property is a reviewed claim that an experiment must preserve.
A property check is a verified client or an executable reference test that states that claim independently of the mutation.
Each property identifies its assumptions and the concrete or ghost observations it constrains.

The initial property set covers:

| Property | Required connection |
| --- | --- |
| Execution integrity | Reads, ordered writes, result, and task identity belong to one callback execution. |
| Read phase | An attempt's prefix comes from its read ticket; commits wait for active tickets. |
| Application | Application evidence names the correct store, run, task, ordered writes, and input permits. |
| Completion | Every input task has accepted completion evidence, including tasks with no accesses. |
| Version refinement | Retained final versions agree with the sequential accepted-access log. |

Freeze the property checks, reference specifications, and their transitive definitions during each experiment.
Protecting only the theorem's text is insufficient if a mutation can change the meaning of a predicate it calls.
Record hashes of the protected sources and reject experiments that change them.
Properties must include verified caller assertions where the intended claim crosses a public interface.

Checks that use the same weak contract as the implementation can share its blind spot.
Review the properties separately and include concrete sequential comparisons where applicable.
Tests should construct valid states through ordinary initialization and lifecycle operations instead of assuming arbitrary token states exist.

## Experiment campaigns

### Implementation mutation

Change executable behavior while keeping contracts and proof annotations fixed.
Initial operators remove an effect, replace a branch condition, substitute an argument, or reuse an earlier result.
Runtime-specific recipes cover discarding recorded reads and retaining stale writes after a retry.

Run both the affected implementation and the protected property checks.
A local assertion failure shows sensitivity at that assertion; it does not by itself establish an end-to-end dependency.
Record the failing obligation and its location rather than reporting only that verification failed.

Some useful mutations need several source edits to remain well typed.
Treat these as one reviewed semantic recipe, with an explicit list of allowed edits.
Do not allow unrestricted combinations that also weaken the judging property.

### Contract weakening

Keep executable behavior unchanged and remove a guarantee visible to callers.
For a function with several postconditions, begin by removing one conjunct at a time.
Check whether the callee and the affected callers still verify.
Failure inside the callee alone does not establish that its callers need the removed guarantee.

Where direct editing obscures the boundary, generate a wrapper with the same preconditions and return type.
The wrapper calls the original function but exports a weaker postcondition.
Verify the wrapper before redirecting a selected caller through it.
Keep the wrapper body opaque to callers during verification so they cannot recover the omitted guarantee by unfolding it.
Expose any guarantee inherent in the return type as a separate limitation of the experiment.

For example, the real commit function may promise both version advancement and application of the intended writes.
A wrapper can perform the same commit while promising only version advancement.
The caller should then fail at an obligation that requires application evidence.
If it verifies, inspect alternative guarantees and whether the public property actually mentions application.

Removing a conjunct is not enough for arbitrary nested predicates.
Later operators must establish the direction of weakening or report that the relation is unknown.
Keep strengthening of preconditions in a separate campaign because it changes the admitted callers.

### Invalid callers

Construct callers that violate one interface requirement while preserving the remaining setup.
Examples include a foreign run identity, a stale prefix, evidence reuse, and a callback with an unmet precondition.
Pair each negative caller with a valid caller that verifies under the same toolchain and configuration.
Use Verus to check tracked ownership directly rather than inventing a runtime representation of arbitrary ghost tokens.

### Vacuity and trust checks

Insert `assert(false)` at selected points expected to be reachable.
If it verifies, report possible contradictory assumptions or an unreachable path.
An intentionally unreachable path is not a verification bug.
Use valid caller examples and concrete successful executions to investigate reachability; failure to prove `false` does not prove consistency.

Record trusted functions and assumptions relevant to each property.
Changing an `external_body` implementation while preserving its contract can leave verification unaffected by design.
Route that experiment to executable tests where possible and identify the untested boundary otherwise.
Do not silently treat unsupported ghost constructs or failed contract translation as successful tests.

## Runner architecture

The first runner uses Python 3.12, the standard library, and TOML case definitions.
Keep existing case transformations as explicit recipes until syntax-based generation is available.
Use a small Rust helper with a compatible `verus_syn` version for later source discovery and edits.
Neither component needs to implement a solver or alter the runtime's production API.

The runner has five responsibilities:

1. Capture the source revision, toolchain, commands, configuration, and protected property files.
1. Verify the baseline and any valid control caller or generated wrapper.
1. Apply a mutation to an isolated copy and validate its scope.
1. Run Verus and optional concrete tests with resource limits.
1. Classify results and write a reproducible report.

Use an immutable Git revision by default.
A future explicit working-tree mode must capture the selected modified and untracked inputs and retain their hashes.
Never mutate the developer's checkout.
Each experiment starts from the same captured source, not the preceding mutant.

Use a repository adapter for commands such as [verus-check.sh](https://github.com/Scofield626/deterv/blob/bcafee328c1d625811ff5b6eb661954df1702b7f/scripts/verus-check.sh) and the selected proof harnesses.
Record crate roots, features, configuration flags, and verification filters.
Check that the intended functions and property harnesses are included; a successful invocation that excludes the target is not evidence.
The initial runner requires structured Verus diagnostics and checks the pinned version.
A text parser would require separate versioned tests before use.
Ambiguous diagnostics produce an inconclusive result.

Future verification-result caching must require a match for source, mutation, property files, toolchain, flags, and applicable test seeds.
Bound concurrent verifier processes and terminate the entire child process group on timeout.
Retain partial logs when a run fails or times out.

### Case definition

The initial schema uses exact source edits and explicit property files.
The following case comes from the standalone example; its suite supplies the command, version, function names, and protected files.

```toml
[[case]]
id = "weaken_contract"
campaign = "contract_weakening"
property = "client_result"
expect = "proof_rejected"
diagnostic = { message = "assertion failed", file = "tools/proofcheck/examples/client.rs", text = "assert(result == input + 1)" }
edit = [{ file = "tools/proofcheck/examples/implementation.rs", before = "result == input + 1,", after = "result >= input," }]
```

The runner checks each exact match and records the patch.
It rejects missing or ambiguous edits, protected-file changes, duplicate case IDs, and unknown configuration fields.
A richer recipe registry and automatic property-dependency discovery are future extensions.
The current suite author must enumerate protected property definitions and their dependencies.
An absent target is a broken case, not a skipped success.

### Result classification

| Outcome | Meaning |
| --- | --- |
| Proof rejected | Verus reports a proof obligation failure in the expected scope. |
| Ownership rejected | The intended identity or resource misuse fails a type, borrow, or tracked-ownership check. |
| Survived | The selected verification succeeds after the intended mutation. |
| Invalid experiment | The edit misses its target, breaks syntax, or causes an unrelated build failure. |
| Inconclusive | A timeout, crash, unsupported construct, or ambiguous result prevents classification. |
| Baseline failed | The unchanged source or control fails; do not judge mutations against it. |

A nonzero exit code is never sufficient to classify a mutation as detected.
Ownership rejection counts as useful interface protection only when it matches the experiment's intended misuse.
Keep proof outcomes separate from concrete test outcomes.
A runtime mismatch plus successful verification is strong evidence of a specification gap only when the input meets the property's assumptions.

The report and its retained artifacts include the property, campaign, source identity, patch, command, tool versions, baseline result, diagnostics, and elapsed time.
Per-command process records provide the arguments and working directory for manual replay.
A future concrete-test adapter must also retain inputs, seeds, bounds, and observed outputs.
Concurrency failures should retain a schedule when the test infrastructure can control it; otherwise mark replay as potentially nondeterministic.
Future review records should retain survivor dispositions such as equivalent behavior, alternative guarantee, intended omission, or confirmed gap with a review reason.
Invalidate dispositions when the relevant source or property changes.

## Historical benchmark and acceptance criteria

Treat PR67 and the PR68–70 stack as separate source histories unless an integration revision is explicitly constructed and verified.
Pin full commit IDs rather than mutable branch names for benchmark runs.
PR68 introduces supporting contracts; it is not independently the fixed runtime for every optimistic case.

| Source of case | Initial experiment |
| --- | --- |
| [PR67](https://github.com/Scofield626/deterv/pull/67) | Omit application, expose only version guarantees, substitute task identity, or reuse application evidence. |
| [PR68](https://github.com/Scofield626/deterv/pull/68) | Exercise phase contracts with active or relabeled read tickets. |
| [PR69](https://github.com/Scofield626/deterv/pull/69) | Discard reads, retain stale retry fields, or bypass callback preconditions. |
| [PR70](https://github.com/Scofield626/deterv/pull/70) | Omit accepted completion evidence or weaken the public success contract. |

For each historical gap, select a before revision and the first applicable fixed revision.
Both unchanged baselines must verify with their pinned toolchains.
Apply semantically matching recipes to both revisions and record any source adaptation.
The before case must reproduce the reviewed survivor; the fixed case must reject it at the intended boundary.
When an interface did not exist before the fix, retain the case as a post-fix regression rather than fabricating a before result.

The first release is accepted when it reproduces the selected historical cases and preserves all existing mutation and negative-test results.
Its own tests must cover missing targets, malformed edits, unrelated compiler errors, unexpected failure locations, timeouts, and process crashes.
Include positive controls for equivalent mutations and successful runs so classification does not merely report every experiment as rejected.
Verify that protected sources remain unchanged and that stored artifacts reproduce representative outcomes.

## Concrete testing and interpretation

Connect `verus-spec-check` through a separate command adapter for supported executable contracts.
Use the existing sequential reference tests for runtime results and shared store state.
Generate small cases with overlapping accesses, branch-dependent reads, absent objects, duplicate write keys, and tasks with no accesses.
Keep concrete reference checks independent of the mutated implementation and ghost bookkeeping.

Report a failure to find a concrete counterexample as limited test evidence, with the explored bounds or budget.
Do not infer equivalence from a passing sample.
For example, always returning an error may satisfy a contract that promises correctness only on success.
Classify that survivor against the stated property; eventual completion requires a separate claim.

Likewise, a caller that survives contract weakening may obtain the same guarantee through another valid interface.
The resulting dependency map describes observed sensitivity to selected experiments, not a complete logical dependency graph.
Avoid a single coverage percentage that mixes proof failures, compiler failures, unsupported cases, and unreviewed survivors.

## Delivery and CI

1. Add the isolated runner, result schema, and tests for classification and replay.
1. Migrate existing recipes and establish the historical benchmark without changing their semantic intent.
1. Add contract weakening and verified client checks for application, execution integrity, and completion.
1. Add syntax-based discovery and the concrete-test adapter.
1. Add selected vacuity checks and broader periodic exploration after the earlier campaigns are stable.

CI currently runs the Python tests and the standalone Verus campaign on tool changes.
The runtime and historical campaigns are available as explicit commands.
A later CI stage can run the known runtime regressions on relevant runtime PR changes.
Fail the gate when an expected rejection becomes a survivor, a target disappears, or an experiment cannot complete reliably.
Run broader generated campaigns separately and require review of new survivors before promoting them to mandatory regressions.
Keep each implementation PR below 500 added and deleted lines against its immediate parent.

Agents can propose recipes and explain survivors.
The runner must apply edits, execute tools, classify diagnostics, and preserve artifacts without requiring an agent's judgment for every run.
Human review remains responsible for the intended properties and for deciding whether a surviving behavior is permitted.

## Initial release

The [Proofcheck guide](../tools/proofcheck/README.md) documents the executable interface and artifact layout.
The standalone example exercises implementation mutation, contract weakening, an equivalent survivor, and a vacuity probe.
The runtime suite covers six reviewed mutations against the newer `verus` runtime history.
The historical suite reproduces discarded reads and stale retry writes on the pinned PR66 revision.

The tool lives on `main`; runtime experiments explicitly select the separate runtime revision.
The initial release does not generate mutations automatically, evaluate concrete reference behavior, or infer proof dependencies.
Those remain the next stages of this design.
