#!/usr/bin/env bash

set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin verified_smoke.rs

cd "$ROOT"
exec ./verified_smoke "$@"
