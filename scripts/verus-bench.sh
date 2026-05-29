#!/usr/bin/env bash

set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin verified_throughput.rs

cd "$ROOT"
exec ./verified_throughput "$@"
