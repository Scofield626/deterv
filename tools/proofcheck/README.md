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
