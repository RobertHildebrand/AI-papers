#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z ${LEAN_PATH:-} ]]; then
  lake update
  lake exe cache get Mathlib.Tactic.Module Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Algebra.Field.ZMod Mathlib.Algebra.BigOperators.Field Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Pi Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Analysis.Convex.Caratheodory Mathlib.Analysis.Convex.Intrinsic Mathlib.Analysis.Convex.KreinMilman Mathlib.Analysis.LocallyConvex.Separation Mathlib.Analysis.Normed.Module.FiniteDimension Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional Mathlib.Analysis.Convex.Extreme Mathlib.NumberTheory.Bertrand Mathlib.Combinatorics.SetFamily.Shatter
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
lean --version
for mod in Grid Rounding Box Lower Transfer Sharp Upper Peeling Residue Positive Lift Andrews Geometry Layers Irred Rounds Rectangles Regions Injection Minima Project Blocks Saturation Realize Gain Extremes Supplement Audit RegionCount Fiber MW ProfileBounds Constancy Search Work Examples Fixed Five Arrangement Wall Zono TypeAudit Solver Algorithms FiniteMax Exponent Bridge FinalAudit Special Triangular Roof Free FullProduct Threshold Sharpness ThresholdAudit Minimum Arithmetic Circuit ScanBits Budget Inspection Result Pivot Edge Reversal Catalogue Cover Coverage SignCount Chambers RawSigns RevisionAudit BFlag BSelect BCensus BAnchor BCount BTransfer BGrid BParity BPartition BPlace BCompare BScale BResult BCorners BSharp BAudit BBounded BBoundAudit PDomain PCap PChart PExact PDirected PSplit PDensity PShear PSafe PFinish PAudit PGap PGapAudit DMarks DBase DCube DSlope DGraph DTile DUpper DCost DPad DLow DClip DResult DLP DAudit DOrder DStack DStackAudit ERound EPivot ETile EWin EMem EMany EShear EChart ELower EOrder EWidth EBox EReflect EBand ENormal EStep EInner ECone EMap EClip ELink EAll ECert ELP EEqual EGaps EAudit; do
  echo "Checking $mod"
  lean -j2 -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean"
done
