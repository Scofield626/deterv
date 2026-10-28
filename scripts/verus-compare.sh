#!/usr/bin/env bash
# Build and run the pessimistic and optimistic runtime comparison benchmark.
#
# Usage:
#   ./scripts/verus-compare.sh [--workers N] [--work-us N] [--dists ...] ...
#   ./scripts/verus-compare.sh --epoch-sizes 10000  # Run one epoch size
#   ./scripts/verus-compare.sh --help
set -euo pipefail

# Block-STM runs from the Cargo library, which needs the Aptos submodule.
VERUS_DEPS_FEATURES=aptos-block-stm
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin benches/compare.rs compare

cd "$ROOT"
exec "$VERUS_BIN_DIR/compare" "$@"
