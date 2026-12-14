import TSP.WeightedRank
namespace TSP.Charged
open Graph Chapter05 Chapter10 Improvements20261105 Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G)

noncomputable def allOverage (x : E → ℝ) : ℝ := ∑ v : d.tree.Child, max (edgeSum x (d.group v)-2) 0

theorem over_nonneg (x : E → ℝ) : 0 ≤ allOverage d x :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem marked_rank (hs : G.IsSimple) {x₀ x : E → ℝ}
    (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpos : ∀ e, 0 < x₀ e)
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hdom : ∀ e, min (x₀ e) 1 ≤ x e) (hn : 3 ≤ Fintype.card V)
    (hpriority : ∀ (v : d.tree.Child) e, e ∈ d.group v → x e = 1 → x (d.treeEdge v) = 1)
    (H : Finset d.tree.Child)
    (hH : ∀ v ∈ H, SurvivingPositive d x v ∧ d.tree.parent v ≠ d.tree.root ∧
      ¬PartitionableVertex G x₀ (d.tree.parent v)) :
    2*((Fintype.card E : ℝ) - (Fintype.card V : ℝ) + 1) + H.card +
      2*(edgeSum x₀ Finset.univ - (Fintype.card V : ℝ)) - allOverage d x + 4 ≤ 2*(Fintype.card V : ℝ) := by
  let p := fun v : d.tree.Child => d.tree.parent v
  let B := H.image p
  have hin : Set.InjOn p (H:Set d.tree.Child) :=
    fun v hv w hw h => surviving_centers_unique d hs hx (by omega) v w (hH v hv).1 (hH w hw).1 h
  have hB : ∀ u ∈ B, EligibleVertex d x₀ u ∧ ¬PartitionableVertex G x₀ u := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    have hh := hH v hv
    exact ⟨surviving_original_eligible d hs hx.1 hcap hdom hpriority v hh.1 hh.2.1,hh.2.2⟩
  have hle (v) (hv : v ∈ H) :=
    surviving_original_le_capped d hs hx.1 hcap hdom hpriority v (hH v hv).1
  have hw := weighted_rank d hs hext hpos hn B hB (by
    intro u hu e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact (hle v hv e he).1.le)
  have hp : penalty G x₀ B ≤ allOverage d x := by
    unfold penalty B
    rw [Finset.sum_image hin]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun v => max (edgeSum x (d.group v)-2) 0)
      (Finset.subset_univ H) (fun _ _ _ => le_max_right _ _))
    apply Finset.sum_le_sum
    intro v hv
    have hd : edgeSum x₀ (G.cut {p v}) ≤ edgeSum x (G.cut {p v}) :=
      Finset.sum_le_sum fun e he => (hle v hv e he).2
    have hg : edgeSum x (d.backGroup v) ≤ edgeSum x (d.group v) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun e _ _ => hx.1 e)
    have hh := (hH v hv).1
    unfold SurvivingPositive degreeExcess at hh
    change 1+(edgeSum x (G.cut {p v})-2) < edgeSum x (d.backGroup v) at hh
    exact max_le_max (by linarith only [hd,hg,hh]) le_rfl
  have hcard : B.card = H.card := Finset.card_image_iff.mpr hin
  rw [hcard] at hw
  linarith only [hw,hp]

theorem weighted_two_ends (hs : G.IsSimple) {x₀ x z : E → ℝ}
    (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpos : ∀ e, 0 < x₀ e)
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hdom : ∀ e, min (x₀ e) 1 ≤ x e) (hn : 3 ≤ Fintype.card V)
    (hpriority : ∀ (v : d.tree.Child) e, e ∈ d.group v → x e = 1 → x (d.treeEdge v) = 1)
    (hz : ∀ e, 0 ≤ z e)
    (hparts : ∀ v, 1 < edgeSum z (d.backGroup v) → PartitionableVertex G x₀ (d.tree.parent v) →
       UnitPartCapacities G z (d.tree.parent v))
    (hproj : ∀ v, 1 < edgeSum z (d.backGroup v) → SurvivingPositive d x v)
    (S T : Finset d.tree.Child) (hdis : Disjoint S T)
    (hall : ∀ v ∈ S ∪ T, 1 < edgeSum z (d.backGroup v) ∧ d.tree.parent v ≠ d.tree.root)
    (hS : ∀ v ∈ S, ¬PartitionableVertex G x₀ (d.tree.parent v))
    (hT : ∀ v ∈ T, TargetTest d z v) :
    2*(d.backEdges.card:ℝ) + ((S.card:ℝ) + T.card) +
      2*(edgeSum x₀ Finset.univ - (Fintype.card V : ℝ)) - allOverage d x + 4 ≤ 2*(Fintype.card V : ℝ) := by
  have h := marked_rank d hs hext hpos hx hcap hdom hn hpriority (S ∪ T) (by
    intro v hv
    have hv' := hall v hv
    refine ⟨hproj v hv'.1, hv'.2, ?_⟩
    rcases Finset.mem_union.mp hv with h|h
    · exact hS v h
    · exact target_forces_label d hs hz hparts v hv'.1 (hT v h))
  rw [Finset.card_union_of_disjoint hdis,Nat.cast_add] at h
  have hid : (d.backEdges.card:ℝ) + Fintype.card V = (Fintype.card E : ℝ) + 1 := by
    exact_mod_cast back_edges_card_identity d
  linarith only [h,hid]

#print axioms marked_rank
#print axioms weighted_two_ends
end TSP.Charged
