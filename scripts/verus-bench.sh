#!/usr/bin/env bash
# Build and run throughput benchmarks; --mode compare-counters compares runtimes.

set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin benches/throughput.rs throughput

cd "$ROOT"
exec "$VERUS_BIN_DIR/throughput" "$@"
