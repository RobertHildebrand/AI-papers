#!/bin/sh
set -eu
cd "$(dirname "$0")"
proofdir=$(mktemp -d)
trap 'rm -rf "$proofdir"' EXIT
export LEAN_PATH="$proofdir:${LEAN_PATH:-}"
lean --version
check() {
  echo "Checking $1"
  lean -s 65536 -DwarningAsError=true -o "$proofdir/$1.olean" "$1.lean"
}
for f in Lot Search Complexity Grid Anchors; do check "$f"; done
if [ "$#" -eq 0 ]; then
 for f in Split Reduction Sources Temporal Physical Continuous Windows Formula Flow RealShop Best AllSlots Rates Bounds Bridge Gap Sharp FloorReal Eta IntegerReal Deadline Structure Sandwich Examples Audit; do
   check "$f"
 done
fi
echo "REPLAY PASSED"
