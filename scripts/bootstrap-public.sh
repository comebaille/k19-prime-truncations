#!/usr/bin/env bash
# Fetch and build only the pinned public dependency, not this private repository.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd -P)"
pub="${K19_PUBLIC_ROOT:-$root/dependencies/quasi-rh}"
pin=37b0c53d8851dc82c964116c4ea87885274ac7c0
cd "$root"
bin="${K19_LEAN_BIN:-$(lean --print-prefix)/bin}"
export PATH="$bin:$PATH"
version="$(lean --version)"
[[ "$version" == *"version 4.34.1"* && "$version" == *"5045d0056413266e57c625dcd7c365b10e377c52"* ]] ||
  { echo "Use Lean 4.34.1 (see lean-toolchain)." >&2; exit 1; }
if [[ ! -e "$pub" ]]; then
  mkdir -p "$(dirname "$pub")"
  git clone --no-checkout https://github.com/AlexKontorovich/quasi-rh.git "$pub"
  git -C "$pub" checkout --detach "$pin"
fi
test "$(git -C "$pub" rev-parse HEAD)" = "$pin"
git -C "$pub" diff --exit-code HEAD -- '*.lean' 'lean-toolchain' 'lake-manifest.json'
cd "$pub"
lake exe cache get
lake build +ElevenTwelfths.Unconditional:olean
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
