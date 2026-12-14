import Lean
import Lean.Replay
open Lean
def isProjectModule (m : Lean.Name) : Bool :=
  (`TSP).isPrefixOf m || m == `WeightedPairs || m == `RefineLeaf || m == `RefineLedger || m == `RefineCosts || m == `RefineGlue || m == `RefineBound || m == `Improvement
/-- Replay only the project on top of its external imports. Run using lean --run ReplayBound.lean. -/
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[
    {module := `Lean},
    {module := `Mathlib.Algebra.BigOperators.Group.Finset.Basic},
    {module := `Mathlib.Algebra.BigOperators.Ring.Finset},
    {module := `Mathlib.Algebra.Order.BigOperators.Group.Finset},
    {module := `Mathlib.Algebra.Order.Floor.Ring},
    {module := `Mathlib.Analysis.Convex.Combination},
    {module := `Mathlib.Analysis.Convex.Extreme},
    {module := `Mathlib.Analysis.Convex.Hull},
    {module := `Mathlib.Analysis.Convex.KreinMilman},
    {module := `Mathlib.Analysis.Convex.Topology},
    {module := `Mathlib.Combinatorics.SimpleGraph.Acyclic},
    {module := `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected},
    {module := `Mathlib.Combinatorics.SimpleGraph.Finite},
    {module := `Mathlib.Combinatorics.SimpleGraph.Maps},
    {module := `Mathlib.Combinatorics.SimpleGraph.Matching},
    {module := `Mathlib.Data.Finset.Basic},
    {module := `Mathlib.Data.Finset.Card},
    {module := `Mathlib.Data.Finset.Sort},
    {module := `Mathlib.Data.Finset.Sum},
    {module := `Mathlib.Data.Finset.SymmDiff},
    {module := `Mathlib.Data.Finset.Union},
    {module := `Mathlib.Data.Fintype.Sigma},
    {module := `Mathlib.Data.Fintype.Sum},
    {module := `Mathlib.Data.Int.ModEq},
    {module := `Mathlib.Data.List.Chain},
    {module := `Mathlib.Data.List.ChainOfFn},
    {module := `Mathlib.Data.List.FinRange},
    {module := `Mathlib.Data.List.MinMax},
    {module := `Mathlib.Data.List.Nodup},
    {module := `Mathlib.Data.List.Range},
    {module := `Mathlib.Data.Nat.Lattice},
    {module := `Mathlib.Data.Real.Archimedean},
    {module := `Mathlib.Data.Real.Basic},
    {module := `Mathlib.Data.Set.Finite.Lemmas},
    {module := `Mathlib.Data.Sym.Card},
    {module := `Mathlib.Logic.Equiv.Fin.Rotate},
    {module := `Mathlib.Logic.Relation},
    {module := `Mathlib.Order.ConditionallyCompleteLattice.Basic},
    {module := `Mathlib.Tactic},
    {module := `Mathlib.Tactic.Linarith},
    {module := `Mathlib.Topology.Order.Compact}] {} 0
  let env ← importModules #[{module := `TSP.Epsilon}, {module := `Improvement}, {module := `TSP.Endpoint}] {} 0
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if isProjectModule env.header.moduleNames[i.toNat]! then
        if (base.find? n).isSome then throw <| IO.userError s!"Existing declaration {n}"
        newConstants := newConstants.insert n ci
  let goals := #[`TSP.MathlibInterface.graphic_bound, `TSP.MathlibInterface.weighted_graphic_bound, `TSP.MathlibInterface.separated_graphic_bound, `TSP.MathlibInterface.improved_tour_of_cut_weights, `TSP.MathlibInterface.strict_general_improvement, `TSP.MathlibInterface.block_comparison, `TSP.MathlibInterface.weighted_comparison, `TSP.MathlibInterface.weighted_certificate, `TSP.MathlibInterface.cutoff_checks, `TSP.MathlibInterface.rank_excess_bound, `TSP.MathlibInterface.balanced_tour, `TSP.MathlibInterface.large_excess_bound, `TSP.MathlibInterface.epsilon_bound, `TSP.MathlibInterface.excess_four_thirds, `TSP.MathlibInterface.relative_gst_saving]
  for goal in goals do
    unless newConstants.contains goal do throw <| IO.userError "Missing theorem"
  IO.println s!"Replaying project with {newConstants.size} constants, skipping unsafe and partial definitions"
  (← IO.getStdout).flush
  let checked ← base.toKernelEnv.replay newConstants
  let mut count := 0
  for (n,ci) in newConstants.toList do
    unless ci.isUnsafe || ci.isPartial do
      if (checked.find? n).isNone then throw <| IO.userError s!"Missing {n} after replay"
      count := count+1
  for goal in goals do
    if (checked.find? goal).isNone then throw <| IO.userError "No theorem after replay"
  IO.println s!"REPLAY PASSED. {count} safe nonpartial declarations, including {goals}."
