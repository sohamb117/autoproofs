#!/usr/bin/env bash
set -euo pipefail
replay=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$replay" rev-parse --show-toplevel)
pin=759cf4a8524d4212e7832046204c90b9361ba2bb
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
if [[ $# -eq 1 ]]; then
    upstream=$1
else
    upstream=$scratch/upstream
    git init --quiet "$upstream"
    git -C "$upstream" fetch --quiet --depth=1 https://github.com/fallnlove/mm325_proof.git "$pin"
fi
git -C "$upstream" show "$pin:MatrixMultiplicationLowerBound25.lean" > "$scratch/MatrixMultiplicationLowerBound25.lean"
cd "$root"
lake build proofs.MatrixMultiplicationRank.RestrictionCuts
lake env lean --root="$scratch" -o "$scratch/MatrixMultiplicationLowerBound25.olean" "$scratch/MatrixMultiplicationLowerBound25.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$2"' sh "$scratch" "$replay/RectangularCutBridge.lean"
