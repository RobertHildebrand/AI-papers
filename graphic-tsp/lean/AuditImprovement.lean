import TSP.Epsilon
import Improvement
import TSP.Endpoint
import Lean
set_option Elab.async false
set_option maxHeartbeats 250000000
def isProjectModule (m : Lean.Name) : Bool :=
  (`TSP).isPrefixOf m || m == `WeightedPairs || m == `RefineLeaf || m == `RefineLedger || m == `RefineCosts || m == `RefineGlue || m == `RefineBound || m == `Improvement

#print TSP.MathlibInterface.cutEdges
#print TSP.MathlibInterface.lpCost
#print TSP.MathlibInterface.SubtourFeasible
#print TSP.MathlibInterface.subtourLP
#print TSP.MathlibInterface.supportGraph
#print TSP.MathlibInterface.vertexDegree
#print TSP.MathlibInterface.IsTour
#print TSP.MathlibInterface.tourLength
#print TSP.MathlibInterface.tsp
#print TSP.MathlibInterface.tinyCost
#check TSP.MathlibInterface.graphic_bound
#print axioms TSP.MathlibInterface.graphic_bound
#check TSP.MathlibInterface.weighted_graphic_bound
#print axioms TSP.MathlibInterface.weighted_graphic_bound
#check TSP.MathlibInterface.separated_graphic_bound
#print axioms TSP.MathlibInterface.separated_graphic_bound
#check TSP.MathlibInterface.improved_tour_of_cut_weights
#print axioms TSP.MathlibInterface.improved_tour_of_cut_weights
#check TSP.MathlibInterface.strict_general_improvement
#print axioms TSP.MathlibInterface.strict_general_improvement
#check TSP.MathlibInterface.block_comparison
#print axioms TSP.MathlibInterface.block_comparison
#check TSP.MathlibInterface.weighted_comparison
#print axioms TSP.MathlibInterface.weighted_comparison
#check TSP.MathlibInterface.weighted_certificate
#print axioms TSP.MathlibInterface.weighted_certificate
#check TSP.MathlibInterface.cutoff_checks
#print axioms TSP.MathlibInterface.cutoff_checks
#check TSP.MathlibInterface.rank_excess_bound
#print axioms TSP.MathlibInterface.rank_excess_bound
#check TSP.MathlibInterface.balanced_tour
#print axioms TSP.MathlibInterface.balanced_tour
#check TSP.MathlibInterface.large_excess_bound
#print axioms TSP.MathlibInterface.large_excess_bound
#check TSP.MathlibInterface.epsilon_bound
#print axioms TSP.MathlibInterface.epsilon_bound
#check TSP.MathlibInterface.excess_four_thirds
#print axioms TSP.MathlibInterface.excess_four_thirds
#check TSP.MathlibInterface.relative_gst_saving
#print axioms TSP.MathlibInterface.relative_gst_saving
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.constants.toList.map Prod.fst |>.filter (fun n =>
    match env.getModuleIdxFor? n with
    | some idx => isProjectModule env.header.moduleNames[idx.toNat]!
    | none => false)
  if names.isEmpty then throwError "Foundation audit found no project declarations"
  let safeNames := names.filter (fun n => !(env.constants.find! n).isUnsafe)
  unless names.length == safeNames.length do throwError "Unsafe declarations in project"
  let directAxioms := safeNames.filter (fun n => (env.constants.find! n).isAxiom)
  let partials := safeNames.filter (fun n => (env.constants.find! n).isPartial)
  unless directAxioms.isEmpty do
    throwError "Project contains axiom declarations: {directAxioms}"
  -- Lean emits an executable companion for each terminating recursive DFS.
  -- Check that no ordinary definition or theorem mentions either companion.
  let workers := [`TSP.Improvements20261105.AdaptiveDFS.run._unsafe_rec,
    `TSP.Chapter05.GreedySearch.run._unsafe_rec]
  for n in partials do
    unless workers.contains n do throwError "Unexpected partial declaration {n}"
  for n in safeNames do
    if !workers.contains n then
      let info := env.constants.find! n
      for w in workers do
        if info.type.getUsedConstants.contains w ||
            ((info.value? (allowOpaque := true)).any fun v => v.getUsedConstants.contains w) then
          throwError "Use of compiler worker {w} by {n}"
  logInfo m!"Compiler workers (no references from ordinary declarations) {partials}"
  let missingRoots := safeNames.filter (fun n => (env.checked.get.find? n).isNone)
  unless missingRoots.isEmpty do
    throwError "Project declarations absent from checked kernel environment: {missingRoots}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for n in safeNames do
    for a in (← collectAxioms n) do
      unless allowed.contains a do
        throwError "Unexpected axiom {a} in {n}"
      if !used.contains a then used := used.push a
  logInfo m!"AUDIT PASSED. Safe declarations {safeNames.length}. Direct axioms {directAxioms.length}. Axioms used {used}."
