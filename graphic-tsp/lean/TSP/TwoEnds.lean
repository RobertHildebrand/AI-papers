import TSP.Improvements20261105.OriginalOwnerCounts
import TSP.PairTransfer

/- A target is charged only if the projected unit capacities are impossible.
   We use the same incident sets and the same uncapped extreme point as GST.
   The elementary packing calculation is adapted from GoodPartitionMassBound. -/
namespace TSP.Improvements20261105
open Graph Chapter05 Chapter10 Classical
open scoped BigOperators
variable {I : Type} [DecidableEq I]
theorem two_part_card_mass_bound (S F : Finset I) (z : I → ℝ) (M : ℝ) (k : ℕ)
    (hF : F ⊆ S) (hM : 0 ≤ M) (hcap : ∀ i ∈ S, z i ≤ M)
    (hleft : (∑ i ∈ F, z i) ≤ 1) (hright : (∑ i ∈ S \ F, z i) ≤ 1)
    (hcount : S.card ≤ 2*k+1) : (∑ i ∈ S, z i) ≤ 1+(k : ℝ)*M := by
  have hb (A : Finset I) (hA : A ⊆ S) (hk : A.card ≤ k) : (∑ i ∈ A, z i) ≤ (k : ℝ)*M := by
    have hh := Finset.sum_le_sum (s := A) (fun i hi => hcap i (hA hi))
    have hc : (A.card : ℝ) ≤ k := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_right hc hM
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    linarith only [hh,hm]
  have hid := Finset.sum_sdiff hF (f := z)
  by_cases hl : F.card ≤ k
  · have hh := hb F hF hl
    linarith only [hh,hright,hid]
  · have hc := Finset.card_sdiff_add_card_eq_card hF
    have hh := hb (S \ F) Finset.sdiff_subset (by omega)
    linarith only [hh,hleft,hid]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G)
def UnitPartCapacities (G : Graph V E) (y : E → ℝ) (u : V) : Prop :=
  ∃ F : Finset E, F ⊆ G.cut {u} ∧ edgeSum y F ≤ 1 ∧ edgeSum y (G.cut {u} \ F) ≤ 1

def TargetTest (z : E → ℝ) (v : d.tree.Child) : Prop :=
  ∃ (k : ℕ) (s M : ℝ), (d.backGroup v).card = 2*k ∧ 0 ≤ M ∧
    (∀ e ∈ d.group v, z e ≤ M) ∧
    z (d.treeEdge v) + edgeSum z (d.backGroup v) = 2-s ∧
    (k : ℝ)*M < 1-s

theorem target_forces_label (hs : G.IsSimple) {x₀ z : E → ℝ} (hz : ∀ e, 0 ≤ z e)
    (hparts : ∀ v, 1 < edgeSum z (d.backGroup v) → PartitionableVertex G x₀ (d.tree.parent v) →
       UnitPartCapacities G z (d.tree.parent v))
    (v : d.tree.Child) (hv : 1 < edgeSum z (d.backGroup v))
    (ht : TargetTest d z v) : ¬ PartitionableVertex G x₀ (d.tree.parent v) := by
  intro hp
  obtain ⟨F,_,hl,hr⟩ := hparts v hv hp
  obtain ⟨k,s,M,hk,hM,hcap,hzsum,hstrict⟩ := ht
  let S := d.group v
  have hS : S ⊆ G.cut {d.tree.parent v} := group_subset_center_cut d hs v
  have hL : edgeSum z (S ∩ F) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun e _ _ => hz e)).trans hl
  have hR : edgeSum z (S \ (S ∩ F)) ≤ 1 := by
    have hsub : S \ (S ∩ F) ⊆ G.cut {d.tree.parent v} \ F := by
      intro e he
      have hh := Finset.mem_sdiff.mp he
      exact Finset.mem_sdiff.mpr ⟨hS hh.1,fun hf => hh.2 (Finset.mem_inter.mpr ⟨hh.1,hf⟩)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hz e)).trans hr
  have hn : d.treeEdge v ∉ d.backGroup v := by simp [DFSData.backGroup]
  have hcard : S.card = 2*k+1 := by
    change (d.group v).card=_
    rw [d.group_eq_insert_backGroup, Finset.card_insert_of_notMem hn,hk]
  have hh := two_part_card_mass_bound S (S ∩ F) z M k Finset.inter_subset_left hM hcap hL hR hcard.le
  change (∑ e ∈ d.group v, z e) ≤ _ at hh
  rw [d.group_eq_insert_backGroup,Finset.sum_insert hn] at hh
  unfold edgeSum at hzsum
  linarith only [hzsum, hstrict, hh]

/-- S and T are the sets of charged source and target children. The caller
    supplies disjointness at the level of children only. No disjointness
    of centers is assumed. -/
theorem two_ends_rank (hs : G.IsSimple) {x₀ x z : E → ℝ}
    (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ)
    (hpos : ∀ e, 0 < x₀ e) (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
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
    2*d.backEdges.card + S.card + T.card + (degreeSlackVertices G x₀).card + 4 ≤
      2 * Fintype.card V := by
  have h := surviving_back_budget d hs hext hpos hx hcap hdom hn hpriority (S ∪ T) (by
    intro v hv
    have hv' := hall v hv
    refine ⟨hproj v hv'.1, hv'.2, ?_⟩
    rcases Finset.mem_union.mp hv with h|h
    · exact hS v h
    · exact target_forces_label d hs hz hparts v hv'.1 (hT v h))
  rw [Finset.card_union_of_disjoint hdis] at h
  omega

#print axioms target_forces_label
#print axioms two_ends_rank
end TSP.Improvements20261105
