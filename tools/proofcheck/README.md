# Proofcheck

Proofcheck tests which guarantees Verus enforces by changing source or weakening contracts.
The verifier adapter retains structured output and matches failures to primary source spans.
It distinguishes proof failures, ownership failures, invalid mutations, and inconclusive runs.
A compiler error or timeout does not count as proof detection.

The adapter expects Verus JSON output from `--output-json --error-format=json`.
Cases must pin a Verus version and name the functions required in a successful verification.
Filtered verification and zero verified obligations are not accepted as successful baselines.
The command adapter is trusted to invoke the intended source with the recorded flags.

Run the adapter tests with Python 3.12 or later on Linux:

```sh
python3 -m unittest discover -s tests -p 'test_proofcheck*.py'
VERUS=/path/to/verus python3 -m unittest discover -s tests -p 'test_proofcheck*.py'
```

The second command also checks real positive, proof-failure, and ownership diagnostics using Verus `0.2026.10.04.426d8b0`.

## Run a suite

```sh
python3 -m tools.proofcheck path/to/cases.toml --revision HEAD \
  --verus /path/to/verus --output /tmp/proofcheck-run
```

The output directory must not exist.
`--repo` selects a source Git repository; `--case ID` selects one or more cases.
The runner archives the selected commit and leaves uncommitted work untouched.
Every case starts from the same verified baseline in its own directory.
A failed baseline stops the campaign.

Suites declare a command argument array, Verus `version`, required `functions`, and `protected` source files.
Optional `support` paths are relative to the suite and are copied into the artifacts.
Commands can use `{verus}`, `{support}`, and `{cache}` placeholders.
The command must emit Verus JSON on stdout and JSON diagnostics on stderr.
Command adapters and case definitions are reviewed inputs, not sandboxed programs.

Each `[[case]]` has an `id`, `campaign`, `property`, `expect`, and an array of `edit` tables.
Each edit names a relative `file` and exact `before` and `after` text.
The match must occur exactly once and must change the source.
Protected files cannot be edited; list the property definitions and their dependencies explicitly.
The runner does not infer that dependency set.

Expected outcomes are `proof_rejected`, `ownership_rejected`, and `survived`.
Rejections require a `diagnostic` table with an exact `message`, relative `file`, and primary-span source `text`.
The source text must overlap the highlighted primary span, not just appear elsewhere on the same line.
Use expected survivors for reviewed controls or historical gaps, not to suppress unexplained results.
Unknown cases, missing edits, unexpected diagnostics, and timeouts fail the gate.

`report.json` records outcomes and source identity.
`source.tar`, `cases.toml`, support files, per-case source trees, patches, and process logs retain the experiment.
Each `process.json` records the argument array and working directory for manual replay while artifacts remain at that location.
Source archives exclude submodule contents; suites needing them must supply a separate reviewed adapter.
Automatic discovery, working-tree snapshots, and concrete-test integration are future extensions.

## Example and runtime regressions

The standalone example checks implementation changes, a weaker helper contract, a permitted equivalent implementation, and an assertion that should fail.
Its client assertion is protected from mutation.
Run it against a commit containing the example files:

```sh
python3 -m tools.proofcheck tools/proofcheck/examples/cases.toml \
  --verus /path/to/verus --output /tmp/proofcheck-example
```

The runtime cases target the newer runtime on `verus`, which is separate from `main`.
They check six failures from the PR67–70 work, including weakening the commit helper's application guarantee while preserving its executable body.
Five cases duplicate edits in the runtime mutation script; the separate runtime integration makes the script read these shared definitions.
The contract cases remain distinct: Proofcheck removes the matching guarantee, while the script removes all application postconditions.
The script retains its broader coverage.
Contract and ghost-evidence changes can leave executable behavior unchanged, so ordinary runtime tests cannot detect those changes.
CI runs the standalone example; run the runtime and historical suites explicitly.

```sh
git fetch origin verus
python3 -m tools.proofcheck tools/proofcheck/cases/runtime.toml \
  --revision origin/verus --verus /path/to/verus --output /tmp/proofcheck-runtime
```

The historical suite reproduces two PR66 gaps: discarded reads and stale writes retained after retry.
Both mutations are expected to survive only on that recorded revision.
The current suite applies the corresponding mutations to the renamed runtime structures and requires rejection.
Both suites first verify their unchanged source; the older success contract is intentionally weaker.

```sh
python3 -m tools.proofcheck tools/proofcheck/cases/pr66-before.toml \
  --revision 3cc53601ebddfff4aa1481413227eee402137c7e \
  --verus /path/to/verus --output /tmp/proofcheck-pr66
```

Use a full clone containing that historical commit, or fetch PR66's history before running it.
The cases are reviewed regression recipes; automatic mutation discovery and full historical coverage of PR67–70 remain separate milestones.
Failure to prove `false` in the example is a sanity check, not a consistency proof.

See the [verification testing design](../../docs/verification-testing-design.md) for the property model, interpretation limits, and later stages.
