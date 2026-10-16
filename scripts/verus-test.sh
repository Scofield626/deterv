#!/usr/bin/env bash

set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin tests/verified_runtime/suite.rs smoke

cd "$ROOT"
"$VERUS_BIN_DIR/smoke" "$@"

compile_verus_bin benches/compare.rs compare
"$VERUS_BIN_DIR/compare" --requests 30 --dists uniform,zipf-0.9 --rates 50000
"$VERUS_BIN_DIR/compare" --requests 30 --workers 1 --objs-per-req 1 --obj-store-size 1 --dists uniform --rates 50000 --lat-stride 1
for epoch_size in 1 7 100; do
    "$VERUS_BIN_DIR/compare" --runtimes verified-optimistic,unverified-optimistic --requests 30 --epoch-size "$epoch_size" --workers 2 --objs-per-req 1 --obj-store-size 1 --dists uniform --rates 50000 --lat-stride 4
done

"$ROOT/scripts/verus-negative-tests.sh"
"$ROOT/scripts/verus-mutation-tests.sh"
