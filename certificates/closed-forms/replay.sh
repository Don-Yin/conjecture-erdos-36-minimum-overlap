#!/usr/bin/env bash
# Replay the certified closed-form upper bounds and symmetric unimodal lower bound.
# No search, optimizer, network, or private checkout is used.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
p=${PYTHON:-python3}
case "${1:-all}" in
  all|stdlib) ;;
  *) echo 'Usage: bash replay.sh [all|stdlib]' >&2; exit 2 ;;
esac
"$p" -B -c 'import sys; sys.exit(0 if __debug__ else "Python assertions are required")'
case "${1:-all}" in
  all)
    "$p" -B "$root/verify.py" --negative-controls --check-receipt "$root/receipt.json"
    ;;
  stdlib)
    "$p" -B "$root/verify.py" --stdlib-only --negative-controls --check-receipt "$root/receipt.json"
    ;;
esac
