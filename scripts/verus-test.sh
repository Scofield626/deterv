#!/usr/bin/env bash

set -euo pipefail

VERUS_DEPS_FEATURES=aptos-block-stm
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

# Later flags override compile_verus_bin's benchmark flags. Smoke tests run unoptimized, with
# debug assertions and overflow checks; compare and TPC-C exercise the optimized runtimes.
prepare_verus_deps
spawn compile_verus_bin tests/verified_runtime/suite.rs smoke -C opt-level=0 -C codegen-units=16
spawn compile_verus_bin benches/compare.rs compare-test -C codegen-units=16
spawn compile_verus_bin benches/tpcc.rs tpcc-test -C codegen-units=16
wait_jobs

cd "$ROOT"
"$VERUS_BIN_DIR/smoke" "$@"
"$VERUS_BIN_DIR/compare-test" --requests 30 --dists uniform,zipf-0.9 --rates 50000
"$VERUS_BIN_DIR/compare-test" --requests 30 --workers 1 --objs-per-req 1 --obj-store-size 1 --dists uniform --rates 50000 --lat-stride 1
"$VERUS_BIN_DIR/compare-test" --runtimes verified-optimistic,unverified-optimistic,block-stm --requests 30 --epoch-sizes 1,7,100 --workers 2 --objs-per-req 1 --obj-store-size 1 --dists uniform --rates 50000 --lat-stride 4
"$VERUS_BIN_DIR/tpcc-test" --requests 2000 --warehouses 2 --customers 3 --items 20 --mix 1,1,1,1,1 --work-us 0 --epoch-sizes 1,7 --workers 2

"$ROOT/scripts/verus-negative-tests.sh"
"$ROOT/scripts/verus-mutation-tests.sh"
"$ROOT/scripts/verus-line-count.sh"
