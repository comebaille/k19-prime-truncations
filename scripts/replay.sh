#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd -P)"
pub="$(cd "${K19_PUBLIC_ROOT:-$root/dependencies/quasi-rh}" && pwd -P)" || {
  echo "Build the pinned public dependency first: bash scripts/bootstrap-public.sh" >&2
  exit 1
}
cd "$root"
bin="${K19_LEAN_BIN:-$(lean --print-prefix)/bin}"
out="${K19_BUILD_DIR:-$root/build/lean}"
mkdir -p "$out"
out="$(cd "$out" && pwd -P)"
if find "$out" -name '*.olean' -print -quit | grep -q .; then
  echo "Refusing to reuse a private olean. Set K19_BUILD_DIR to a new empty directory." >&2
  exit 1
fi
test "$(git -C "$pub" rev-parse HEAD)" = 37b0c53d8851dc82c964116c4ea87885274ac7c0
test "$(git -C "$pub/.lake/packages/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
test "$(cat "$pub/lean-toolchain")" = leanprover/lean4:v4.34.1
git -C "$pub" diff --exit-code HEAD -- '*.lean' 'lean-toolchain' 'lake-manifest.json'
git -C "$pub/.lake/packages/mathlib" diff --exit-code HEAD -- '*.lean'
test -s "$pub/.lake/build/lib/lean/ElevenTwelfths/Unconditional.olean"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export PATH="$bin:$PATH"
version="$(lean --version)"
[[ "$version" == *"version 4.34.1"* && "$version" == *"5045d0056413266e57c625dcd7c365b10e377c52"* ]]
printf '%s\nPublic source: %s\nMathlib: %s\n' "$version"   "$(git -C "$pub" rev-parse HEAD)" "$(git -C "$pub/.lake/packages/mathlib" rev-parse HEAD)"
paths=("$out" "$pub/.lake/build/lib/lean")
for pkg in "$pub"/.lake/packages/*; do
  if [[ -d "$pkg/.lake/build/lib/lean" ]]; then paths+=("$pkg/.lake/build/lib/lean"); fi
done
(IFS=:; export LEAN_PATH="${paths[*]}";
 cd "$root"
 python3 scripts/replay.py "$out" "$pub"
 echo "Replaying endpoint declarations with the kernel:"
 leanchecker -v ElevenTwelfths.Unconditional K19PublicZeroFreeCandidate
)
