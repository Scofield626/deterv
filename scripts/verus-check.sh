#!/usr/bin/env bash
# Run Verus verification on the deterv crate.
#
# Usage:
#   ./scripts/verus-check.sh          # verify all
#   ./scripts/verus-check.sh --help   # pass extra flags to verus
set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

# Liveness relies on termination checks, so no Rust source may opt out.
if grep -rnE --include='*.rs' --exclude-dir=target --exclude-dir=third_party \
    'exec_allows_no_decreases_clause|assume_termination' "$ROOT"; then
    echo "error: verified code opts out of termination checking" >&2
    exit 1
fi

run_verus --crate-type lib verify.rs "$@"
