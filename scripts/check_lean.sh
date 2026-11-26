#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
project=$(cd "${1:?Pass the pinned upstream lean project directory}" && pwd)
cd "$project"
mapfile -t modules < <(sed -nE 's/^(public )?import (Mathlib[.][A-Za-z0-9_.]+).*$/\2/p' "$repo"/lean/*.lean Conjectures/CaioloFerroniHoster*.lean | sort -u)
lake exe cache get "${modules[@]}"
lake build Conjectures.CaioloFerroniHoster
lake env python3 "$repo/replay.py"
builddir=$(mktemp -d)
trap 'rm -rf "$builddir"' EXIT
lake env lean -j1 -DwarningAsError=true -R "$repo/lean" -o "$builddir/PathThresholds.olean" "$repo/lean/PathThresholds.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker -v PathThresholds' sh "$builddir"
