#!/usr/bin/env bash
# Positive controls must verify; unsound callers must fail at their precondition.
set -euo pipefail
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

output="$(mktemp)"
trap 'rm -f "$output"' EXIT
run_verus --crate-type lib tests/verus/pool_preconditions.rs
for case in reject_submit reject_detached; do
    if run_verus --crate-type lib tests/verus/pool_preconditions.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    if ! grep -q 'precondition not satisfied' "$output"; then
        cat "$output" >&2
        exit 1
    fi
    echo "$case: rejected at the submission precondition"
done
