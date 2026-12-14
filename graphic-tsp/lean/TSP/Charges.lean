import TSP.FeePartition
import TSP.GainGlobalRefinedCost
import TSP.WholeMatching
import TSP.Sparsity
namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
set_option maxHeartbeats 2500000
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

theorem overage_eq (hb : ∀ e, x e ≤ 1) : allOverage d x = Chapter11.totalOverage d x := by
  let A := univ.image (fun i : d.StarIndex => i.1)
  have hh : (∑ s ∈ A, Chapter11.childOverage d x s) = Chapter11.totalOverage d x :=
    sum_image (fun i _ j _ he => Subtype.ext he)
  rw [← hh]
  symm
  apply sum_subset (subset_univ A)
  intro i _ hi
  have h : ¬ (d.backGroup i).Nonempty := fun ht => hi (mem_image.mpr ⟨⟨i,ht⟩,mem_univ _,rfl⟩)
  unfold Chapter11.childOverage
  rw [d.group_singleton_of_inactive i h,edgeSum,sum_singleton]
  exact max_eq_right (by linarith [hb (d.treeEdge i)])

noncomputable def refund (x z : E → ℝ) (a : GatedDrops d) (S T : Finset d.tree.Child) (i : d.tree.Child) :=
  if i ∈ a.selectedHeads d then
    refinedIncidenceCharge d x z S T i - sharp_refinedIncidenceCharge d x z S T i else 0

theorem refund_budget (C : Cover d x z) (J : Finset (Cell d)) (hJ : J ⊆ fixedMatchingStarPairs d x z C)
    (a : GatedDrops d) (S T : Finset d.tree.Child) (hm : ∀ i, edgeSum z (d.backGroup i) ≤ 2) :
    (∑ p ∈ J, refund d x z a S T p.1.1) ≤ cutSaving d x z a S T := by
  have hn (i : d.tree.Child) : 0 ≤ refund d x z a S T i := by
    unfold refund
    split
    · exact sub_nonneg.mpr (sharp_discount d x z S T i (hm i))
    · exact le_rfl
  refine (fee_subset d C J hJ _ hn).trans ((sum_le_sum_of_subset_of_nonneg
    (subset_univ C.matching) (fun i _ _ => hn i)).trans ?_)
  unfold refund cutSaving
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib]

theorem labels_budget (x₀ : E → ℝ) (C : Cover d x z) (J : Finset (Cell d)) (hJ : J ⊆ fixedMatchingStarPairs d x z C) :
    (∑ p ∈ J, (flag d x₀ z p.1.1 + flag d x₀ z p.2.1)) ≤ labelSum d x₀ C := by
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (fee_subset d C J hJ
    (fun i => flag d x₀ z i + flag d x₀ z (unaryNext d i)) (by
      intro i; unfold flag; split_ifs <;> norm_num))
  intro p hp
  rw [(mem_filter.mp (hJ hp)).2.2]

theorem back_budget (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpos : ∀ e, 0 < x₀ e)
    (ho : edgeSum x₀ univ = G.subtourLP) (C : Cover d x z) (J : Finset (Cell d))
    (hJ : J ⊆ fixedMatchingStarPairs d x z C) :
    (∑ p ∈ J, (backs d p.1.1 + backs d p.2.1)) ≤ G.subtourLP := by
  have h0 := sparse_positive hs hext hpos hc.1
  have h1 := subtourLP_ge_card G hc.2.1 (by have := hc.1; omega)
  have iden : (d.backEdges.card:ℝ) + Fintype.card V = (Fintype.card E : ℝ) + 1 := by
    exact_mod_cast back_edges_card_identity d
  have h2 := matched_backs d C _ (Subset.refl C.matching)
  rw [ho] at h0
  refine le_trans (le_of_eq (sum_congr rfl ?_)) ((fee_subset d C J hJ
    (fun i => backs d i + backs d (unaryNext d i)) (by
      intro i; exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans ?_)
  · intro p hp
    rw [(mem_filter.mp (hJ hp)).2.2]
  · linarith only [h0,h1,iden,h2]
end TSP.Charged
