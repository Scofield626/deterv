#!/usr/bin/env bash

set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin tests/verified_runtime/suite.rs smoke

cd "$ROOT"
"$VERUS_BIN_DIR/smoke" "$@"

compile_verus_bin benches/throughput.rs throughput
"$VERUS_BIN_DIR/throughput" --mode compare-counters --rounds 1
"$VERUS_BIN_DIR/throughput" --mode compare-counters --rounds 1 --dist zipf-0.9 --obj-store-size 8
"$VERUS_BIN_DIR/throughput" --mode compare-counters --rounds 1 --workers 1 --obj-store-size 1 --objs-per-req 1

"$ROOT/scripts/verus-negative-tests.sh"
"$ROOT/scripts/verus-mutation-tests.sh"
