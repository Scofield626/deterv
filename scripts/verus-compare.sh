#!/usr/bin/env bash
# Build and run the verified-vs-unverified runtime comparison benchmark.
#
# Usage:
#   ./scripts/verus-compare.sh [--workers N] [--work-us N] [--dists ...] ...
#   ./scripts/verus-compare.sh --help
set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin benches/verified/compare.rs compare

cd "$ROOT"
exec "$VERUS_BIN_DIR/compare" "$@"
