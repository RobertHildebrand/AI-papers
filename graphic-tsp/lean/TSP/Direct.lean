import TSP.MarkedRank
namespace TSP.Charged
open Graph Chapter05 Chapter10 Improvements20261105 Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G)

/-- Test on capped coordinates alone. For a unary receiver its left side
    equals 2 minus the incoming tree-plus-upward mass. -/
def DirectTest (x : E → ℝ) (v : d.tree.Child) : Prop :=
  ∃ (k : ℕ) (M : ℝ), 1 ≤ k ∧ (d.group v).card ≤ 2*k+1 ∧ 0 ≤ M ∧
    (∀ e ∈ d.group v, x e ≤ M) ∧
    1+(k:ℝ)*M < edgeSum x (d.group v) - degreeExcess G x (d.tree.parent v)

theorem direct_test (hs : G.IsSimple) {x₀ x : E → ℝ}
    (h₀ : G.SubtourFeasible x₀) (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hdom : ∀ e, min (x₀ e) 1 ≤ x e) (hn : 3 ≤ Fintype.card V)
    (hpriority : ∀ (v : d.tree.Child) e, e ∈ d.group v → x e = 1 → x (d.treeEdge v) = 1)
    (v : d.tree.Child) (ht : DirectTest d x v) :
    SurvivingPositive d x v ∧ ¬ PartitionableVertex G x₀ (d.tree.parent v) := by
  obtain ⟨k,M,hk,hc,hM,hm,hgt⟩ := ht
  have hv : SurvivingPositive d x v := by
    have hq := hm _ ((d.mem_group v _).mpr (d.anchor_treeEdge v))
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hh : edgeSum x (d.group v) = x (d.treeEdge v) + edgeSum x (d.backGroup v) := by
      rw [d.group_eq_insert_backGroup,edgeSum,Finset.sum_insert (by simp [DFSData.backGroup]),edgeSum]
    unfold SurvivingPositive
    linarith only [hq,hh,hgt,mul_le_mul_of_nonneg_right hk' hM]
  refine ⟨hv,?_⟩
  rintro ⟨F,hF,hl,hr⟩
  let S := d.group v
  have hS : S ⊆ G.cut {d.tree.parent v} := group_subset_center_cut d hs v
  have hle (e) (he : e ∈ G.cut {d.tree.parent v}) :=
    (surviving_original_le_capped d hs hx.1 hcap hdom hpriority v hv e he).2
  have hL : edgeSum x₀ (S ∩ F) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun e _ _ => h₀.1 e)).trans_eq hl
  have hR : edgeSum x₀ (S \ (S ∩ F)) ≤ 1 := by
    have hsub : S \ (S ∩ F) ⊆ G.cut {d.tree.parent v} \ F := by
      intro e he
      have hh := Finset.mem_sdiff.mp he
      exact Finset.mem_sdiff.mpr ⟨hS hh.1,fun hf => hh.2 (Finset.mem_inter.mpr ⟨hh.1,hf⟩)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => h₀.1 e)).trans_eq hr
  have hpack : edgeSum x₀ S ≤ 1+(k:ℝ)*M := two_part_card_mass_bound S (S ∩ F) x₀ M k
    Finset.inter_subset_left hM (fun e he => (hle e (hS he)).trans (hm e he)) hL hR hc
  have htr := incident_projection_transfer G x₀ x (d.tree.parent v) hle S hS
  have hnn := degreeExcess_nonnegative G h₀ (by omega) (d.tree.parent v)
  change 1+(k:ℝ)*M < edgeSum x S - _ at hgt
  linarith only [hgt,htr,hpack,hnn]

theorem direct_rank (hs : G.IsSimple) {x₀ x : E → ℝ}
    (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpos : ∀ e, 0 < x₀ e)
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hdom : ∀ e, min (x₀ e) 1 ≤ x e) (hn : 3 ≤ Fintype.card V)
    (hpriority : ∀ (v : d.tree.Child) e, e ∈ d.group v → x e = 1 → x (d.treeEdge v) = 1)
    (S T : Finset d.tree.Child) (hdis : Disjoint S T)
    (hall : ∀ v ∈ S ∪ T, d.tree.parent v ≠ d.tree.root)
    (hS : ∀ v ∈ S, SurvivingPositive d x v ∧ ¬PartitionableVertex G x₀ (d.tree.parent v))
    (hT : ∀ v ∈ T, DirectTest d x v) :
    2*(d.backEdges.card:ℝ) + ((S.card:ℝ) + T.card) +
      2*(edgeSum x₀ Finset.univ - (Fintype.card V : ℝ)) - allOverage d x + 4 ≤ 2*(Fintype.card V : ℝ) := by
  have h := marked_rank d hs hext hpos hx hcap hdom hn hpriority (S ∪ T) (by
    intro v hv
    have hpos' : SurvivingPositive d x v ∧ ¬PartitionableVertex G x₀ (d.tree.parent v) := by
      rcases Finset.mem_union.mp hv with h|h
      · exact hS v h
      · exact direct_test d hs hext.1 hx hcap hdom hn hpriority v (hT v h)
    exact ⟨hpos'.1,hall v hv,hpos'.2⟩)
  rw [Finset.card_union_of_disjoint hdis,Nat.cast_add] at h
  have hid : (d.backEdges.card:ℝ) + Fintype.card V = (Fintype.card E : ℝ) + 1 := by
    exact_mod_cast back_edges_card_identity d
  linarith only [h,hid]

#print axioms direct_rank
end TSP.Charged
