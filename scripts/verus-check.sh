#!/usr/bin/env bash
# Run Verus verification on the deterv crate.
#
# Usage:
#   ./scripts/verus-check.sh          # verify all
#   ./scripts/verus-check.sh --help   # pass extra flags to verus
set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

run_verus --crate-type lib verify.rs "$@"
