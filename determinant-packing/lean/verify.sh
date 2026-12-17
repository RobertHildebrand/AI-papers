#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -n "${MATHLIB_PACKAGES:-}" ]]; then
  test "$(git -C "$MATHLIB_PACKAGES/mathlib" rev-parse HEAD)" = 85e3a25e006c35636f0e53b0e9296caca2685bc0
  export LEAN_PATH=""
  for dir in "$MATHLIB_PACKAGES"/*/.lake/build/lib/lean; do
    LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$dir"
  done
elif [[ "${1:-}" != --in-lake ]]; then
  lake update
  lake exe cache get
  exec lake env bash verify.sh --in-lake
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for f in Imports Base Literature Local Pack LinearDelta Dyadic Corner Cover Arithmetic Transfer Radial Prune Listing Levels Objective Polar BetaMoment GaugeMoment Profile Supply Weighted Endpoints Support UnitBody Tiles Lens GeometricPack Signed Boundary HullDet Scale ConeMoment JoinBody Sections Reflected Sharp Formulas Residue LayerRank Expose LayerVertex Grid BoxRank Binary Ellipsoid; do
  echo "$f"
  lean -DwarningAsError=true -o "$build/$f.olean" "$f.lean"
done
echo PASS
