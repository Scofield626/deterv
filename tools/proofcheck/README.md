# Proofcheck

Proofcheck tests which guarantees Verus enforces by changing source or weakening contracts.
The verifier adapter retains structured output and matches failures to primary source spans.
It distinguishes proof failures, ownership failures, invalid mutations, and inconclusive runs.
A compiler error or timeout does not count as proof detection.

The adapter expects Verus JSON output from `--output-json --error-format=json`.
Cases must pin a Verus version and name the functions required in a successful verification.
Filtered verification and zero verified obligations are not accepted as successful baselines.
The command adapter is trusted to invoke the intended source with the recorded flags.

Run the adapter tests with Python 3.11 or later on Linux:

```sh
python3 -m unittest discover -s tests -p 'test_proofcheck*.py'
VERUS=/path/to/verus python3 -m unittest discover -s tests -p 'test_proofcheck*.py'
```

The second command also checks real positive, proof-failure, and ownership diagnostics using Verus `0.2026.10.04.426d8b0`.
The isolated case runner and repository cases follow in separate changes.
