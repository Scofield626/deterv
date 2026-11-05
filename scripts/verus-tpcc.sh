#!/usr/bin/env bash
# Build and run the TPC-C benchmark over the pessimistic, optimistic, and Block-STM runtimes.
#
# Usage:
#   ./scripts/verus-tpcc.sh [--items N] [--mix 45,43,4,4,4] ...
#   ./scripts/verus-tpcc.sh --csv  # One CSV row per run
#   ./scripts/verus-tpcc.sh --help
set -euo pipefail

VERUS_DEPS_FEATURES=aptos-block-stm
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin benches/tpcc.rs tpcc

cd "$ROOT"
exec "$VERUS_BIN_DIR/tpcc" "$@"
