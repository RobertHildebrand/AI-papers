import TSP.Improvements20261105.EnlargedRepairPoint
import TSP.Improvements20261105.FixedCoverAdjustments
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace TSP.Improvements20261105
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G)
theorem coveredPIncrease_admissible (hs : G.IsSimple) (x z : E → ℝ)
    (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V) (hcap : ∀ e, x e ≤ 1)
    (hm : ∀ s, edgeSum z (d.backGroup s) = edgeSum x (d.backGroup s) -
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (P Q : ℝ) (hP : 0 < P) (hQ : 0 ≤ Q) (C : ProjectedCoverWitness d x z P Q) :
    AdmissibleAdjustment d x (fun i => coveredPIncrease d x P Q C.cover i.1) := by
  intro i _
  have hb := coveredPIncrease_bounds d hs x z hx hn hcap hm P Q hP hQ C i.1
  have hxi := degreeExcess_nonnegative G hx hn (d.tree.parent i.1)
  have ha : 0 ≤ edgeSum x (d.backGroup i.1) := Finset.sum_nonneg (fun e _ => hx.1 e)
  have he : survivingExcess d x i.1 ≤ edgeSum x (d.backGroup i.1) := by
    unfold survivingExcess
    exact max_le (by linarith) ha
  exact ⟨hb.1, le_min (hb.2.trans he) (hb.2.trans (survivingExcess_bounds d hs hx hcap i.1).2)⟩

end TSP.Improvements20261105
