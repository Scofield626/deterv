#!/usr/bin/env bash

set -euo pipefail

VERUS_DEPS_FEATURES=aptos-block-stm
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

# Rejection checks run alongside the runtime tests.
prepare_verus_deps
"$ROOT/scripts/verus-negative-tests.sh" &
negative=$!
"$ROOT/scripts/verus-mutation-tests.sh" &
mutation=$!

# Later flags override compile_verus_bin's benchmark flags; smoke tests need no optimization.
compile_verus_bin tests/verified_runtime/suite.rs smoke -C opt-level=0 -C codegen-units=16

cd "$ROOT"
"$VERUS_BIN_DIR/smoke" "$@"

compile_verus_bin benches/compare.rs compare-test -C codegen-units=16
"$VERUS_BIN_DIR/compare-test" --requests 30 --dists uniform,zipf-0.9 --rates 50000
"$VERUS_BIN_DIR/compare-test" --requests 30 --workers 1 --objs-per-req 1 --obj-store-size 1 --dists uniform --rates 50000 --lat-stride 1
"$VERUS_BIN_DIR/compare-test" --runtimes verified-optimistic,unverified-optimistic,block-stm --requests 30 --epoch-sizes 1,7,100 --workers 2 --objs-per-req 1 --obj-store-size 1 --dists uniform --rates 50000 --lat-stride 4
compile_verus_bin benches/tpcc.rs tpcc-test -C codegen-units=16
"$VERUS_BIN_DIR/tpcc-test" --requests 2000 --warehouses 2 --customers 3 --items 20 --mix 1,1,1,1,1 --work-us 0 --epoch-sizes 1,7 --workers 2

wait "$negative"
wait "$mutation"
"$ROOT/scripts/verus-line-count.sh"
