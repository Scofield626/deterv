#!/usr/bin/env bash
# Count trusted, spec, proof, and exec lines with Verus's line_count tool.
# Fail if a `#[verifier::external]` item lies outside a trusted file (see docs/verus-tcb.md).
#
# Usage:
#   ./scripts/verus-line-count.sh      # summary table
#   ./scripts/verus-line-count.sh -p   # also print each line's category
set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

LINE_COUNT="${LINE_COUNT:-$(dirname "$(command -v "$VERUS")")/line_count}"
DEPS="$ROOT/verify.d"
TRUSTED='^#!\[cfg_attr\(verus_keep_ghost, verus::trusted\)\]'

run_verus --crate-type lib verify.rs --no-verify --emit=dep-info="$DEPS"
# line_count resolves source paths relative to the dep-info file.
(cd "$ROOT" && "$LINE_COUNT" --deps "$DEPS" --proofs-arent-trusted "$@")

# line_count skips external code, so it must sit in, or include, a trusted file.
status=0
for file in $(head -1 "$DEPS" | cut -d: -f2-); do
    grep -Eq "$TRUSTED" "$ROOT/$file" && continue
    while IFS=: read -r n _; do
        path=$(sed -n "$((n + 1))s/^#\[path = \"\(.*\)\"\]$/\1/p" "$ROOT/$file")
        if [[ -z "$path" ]] || ! grep -Eq "$TRUSTED" "$(dirname "$ROOT/$file")/$path"; then
            echo "error: $file:$n: #[verifier::external] outside a trusted file" >&2
            status=1
        fi
    done < <(grep -n '^\s*#\[verifier::external\]' "$ROOT/$file")
done
exit "$status"
