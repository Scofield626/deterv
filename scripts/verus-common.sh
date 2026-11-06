#!/usr/bin/env bash

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
VERUS="${VERUS:-verus}"
VERUS_VERSION="0.2026.10.04.426d8b0"
VERUS_RUST_TOOLCHAIN="1.98.1"
VERUS_DEPS_TARGET_DIR="$ROOT/target/verus-deps"
VERUS_BIN_DIR="$ROOT/target/verus-bin"

prepare_verus_deps() {
    [[ -z "${DETERV_RLIB:-}" ]] || return 0
    # Build dependency rlibs OPTIMIZED (--release). The runnable benchmark
    # binaries link against these, so a debug (opt-level=0) build of tokio /
    # dashmap silently caps measured throughput by ~4-5x (see commit message).
    # Release rlibs are also fine for verification-only linking via run_verus.
    (
        cd "$ROOT" || exit
        CARGO_TARGET_DIR="$VERUS_DEPS_TARGET_DIR" cargo +"$VERUS_RUST_TOOLCHAIN" build --locked --no-default-features ${VERUS_DEPS_FEATURES:+--features "$VERUS_DEPS_FEATURES"} --lib --release --quiet
    )

    local rel="$VERUS_DEPS_TARGET_DIR/release"
    # The Block-STM feature also builds dashmap 7; select dashmap 6 by its source path.
    DASHMAP_RLIB="$(grep -l 'dashmap-6\.' "$rel"/deps/libdashmap-*.rlib | head -1 || true)"
    TOKIO_RLIB="$(find "$rel" -name 'libtokio-*.rlib' | head -1)"
    CROSSBEAM_RLIB="$(find "$rel" -name 'libcrossbeam_channel-*.rlib' | head -1)"
    JEMALLOC_RLIB="$(find "$rel" -name 'libtikv_jemallocator-*.rlib' | head -1)"
    DETERV_RLIB="$rel/libdeterv.rlib"
    DEPS_DIR="$(dirname "$DASHMAP_RLIB")"

    if [[ -z "$DASHMAP_RLIB" || -z "$TOKIO_RLIB" || -z "$CROSSBEAM_RLIB" || -z "$JEMALLOC_RLIB" ]]; then
        echo "error: could not find rlibs in $VERUS_DEPS_TARGET_DIR" >&2
        exit 1
    fi
    export DASHMAP_RLIB TOKIO_RLIB CROSSBEAM_RLIB JEMALLOC_RLIB DETERV_RLIB DEPS_DIR
}

# Run "$@" in the background, at most VERUS_JOBS (default: CPU count) at once;
# wait_jobs fails if any job failed.
JOB_PIDS=()
spawn() {
    while (( $(jobs -rp | wc -l) >= ${VERUS_JOBS:-$(nproc)} )); do wait -n || true; done
    "$@" &
    JOB_PIDS+=($!)
}
wait_jobs() {
    local pid failed=0
    for pid in "${JOB_PIDS[@]}"; do wait "$pid" || failed=1; done
    return "$failed"
}

run_verus() {
    local version_output
    # Capture all output; `grep -q` can close the pipe early and fail under pipefail.
    if ! version_output="$("$VERUS" --version)" || [[ "$version_output" != *"Version: $VERUS_VERSION"* ]]; then
        echo "error: use Verus $VERUS_VERSION (set VERUS to its executable path)" >&2
        return 1
    fi
    prepare_verus_deps
    (
        cd "$ROOT" || exit
        "$VERUS" --edition=2021 \
            --extern dashmap="$DASHMAP_RLIB" \
            --extern tokio="$TOKIO_RLIB" \
            --extern crossbeam_channel="$CROSSBEAM_RLIB" \
            --extern tikv_jemallocator="$JEMALLOC_RLIB" \
            --extern deterv="$DETERV_RLIB" \
            -L dependency="$DEPS_DIR" \
            "$@"
    )
}

compile_verus_bin() {
    local crate_root="$1"
    local name="$2"
    shift 2

    mkdir -p "$VERUS_BIN_DIR"
    rm -f "$VERUS_BIN_DIR/$name"
    # `-C opt-level=3` is passed through to the post-verification rustc compile.
    # Without it the produced binary is unoptimized (verus --compile defaults to
    # opt-level=0), which is the dominant cause of artificially low throughput.
    run_verus --crate-type bin "$crate_root" --compile -C opt-level=3 -C codegen-units=1 \
        -o "$VERUS_BIN_DIR/$name" "$@"

    if [[ ! -x "$VERUS_BIN_DIR/$name" ]]; then
        echo "error: expected compiled binary at $VERUS_BIN_DIR/$name" >&2
        exit 1
    fi
}
