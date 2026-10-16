#!/usr/bin/env bash
# Build and run the pessimistic and optimistic runtime comparison benchmark.
#
# Usage:
#   ./scripts/verus-compare.sh [--workers N] [--work-us N] [--dists ...] ...
#   ./scripts/verus-compare.sh --epoch-size 10000  # Run one epoch-size setting
#   ./scripts/verus-compare.sh --help
set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin benches/compare.rs compare

cd "$ROOT"
epoch_sizes=(1000 10000 100000)
for arg in "$@"; do
    case "$arg" in
        --help|-h)
            printf 'Script default: epoch sizes %s (three runs).\n\n' "${epoch_sizes[*]}"
            exec "$VERUS_BIN_DIR/compare" "$@"
            ;;
        --epoch-size)
            exec "$VERUS_BIN_DIR/compare" "$@"
            ;;
    esac
done
for epoch_size in "${epoch_sizes[@]}"; do
    "$VERUS_BIN_DIR/compare" --epoch-size "$epoch_size" "$@"
done
