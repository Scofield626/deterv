#!/usr/bin/env bash

set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin tests/verified_runtime/suite.rs smoke

cd "$ROOT"
"$VERUS_BIN_DIR/smoke" "$@"
compile_verus_bin benches/throughput.rs throughput
for mode in pessimistic-counters optimistic-counters; do
    "$VERUS_BIN_DIR/throughput" --mode "$mode" --requests 8 --rounds 1 --workers 2
    "$VERUS_BIN_DIR/throughput" --mode "$mode" --requests 8 --rounds 1 --workers 2 \
        --obj-store-size 1 --objs-per-req 1 --spin-iters 20
done
"$ROOT/scripts/verus-negative-tests.sh"
"$ROOT/scripts/verus-mutation-tests.sh"
