import TSP.FeePartition
import TSP.Improvements20261105.RemainingMatchingPartition
import TSP.Improvements20261105.NoPairLeafOwners
import TSP.GainCanonicalProjectedAllLeafCost
namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
set_option maxHeartbeats 5000000
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable {G : Graph V E} (d : DFSData G) {x z : E → ℝ}

theorem outside_high (hs : G.IsSimple) (hx : G.SubtourFeasible x)
    (C : Cover d x z) (a : GatedDrops d) (i : d.StarIndex)
    (hi : i.1 ∈ C.matching) (hw : 0 < weight d x i.1) :
    i ∉ a.selectedHighQHeads d x z C := by
  intro hm
  obtain ⟨j,hj,hm⟩ := mem_biUnion.mp hm
  have hj' := (mem_filter.mp hj).2
  have hp := (mem_filter.mp (C.link_subset hi)).2.2.1
  rcases (mem_highQGroupChildren d x z C j.1 i.1).mp (mem_filter.mp hm).2 with he|he|⟨hn,he⟩
  · exact hj'.1.2.2 (mem_union.mpr (Or.inl (mem_image.mpr ⟨i.1,hi,he⟩)))
  · have hv := surviving_incoming_complement d hs x hx i.1 j.1
      (by rw [he]; exact projectionLinks_parent d x _ hj'.1.2.1) hp
    have ho : 0 ≤ outgoingBackMass d x i.1 := sum_nonneg fun e _ => hx.1 e
    have hh := (lt_max_iff.mp hw).resolve_right (lt_irrefl _)
    unfold linkValue priceP priceQ at hh
    linarith only [hv,ho,hx.1 (d.treeEdge i.1),hj'.2.1,hh]
  · exact disjoint_left.mp (matching_inj d C).2 hi (mem_image.mpr ⟨_,hn,he.symm⟩)


theorem fee_union (x : E → ℝ) (A B : Finset (Cell d)) :
    (∑ p ∈ A ∪ B, fee d x p) ≤ (∑ p ∈ A, fee d x p)+(∑ p ∈ B, fee d x p) := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => fee_nonneg d x p)

theorem fee_cover (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V)
    (hb : ∀ e, x e ≤ 1) (hw : Winner d x) {x₀ : E → ℝ} (Z : Projection d x₀ x z)
    (C : Cover d x z) (P : GatePlan d) (a : GatedDrops d) :
    (41/519)*totalH d C ≤
      4*(∑ i ∈ a.paidLeafHeads d P x, backs d i.1) + leafFee d x z C P a +
        (∑ p ∈ a.internalMatchingPairs d P x z C, fee d x p) := by
  let T := fixedMatchingStarPairs d x z C
  let I := a.paidLeafHeads d P x
  let A := T.filter (fun p => p.1 ∈ I)
  let J := a.internalMatchingPairs d P x z C
  let M := a.matchingPairsForRoots d P x z C (a.multiplePairLeafRoots d P x z C)
  let L := a.matchingPairsForRoots d P x z C (a.largeRemainingLeafRoots d P x z C)
  let S := a.matchingPairsForRoots d P x z C (a.solePairLeafRoots d P x z C)
  let E1 := a.matchingPairsForRoots d P x z C (a.oneExtraBackLeafRoots d P x z C)
  let B := a.matchingPairsForRoots d P x z C (a.twoBackSingleLeafRoots d P x z C)
  let D := a.matchingPairsForRoots d P x z C (a.twoBackTwoHeadLeafRoots d P x z C)

  let U := A ∪ M ∪ L ∪ S ∪ E1 ∪ B ∪ D ∪ J
  have hsub : T.filter (fun p => 0 < weight d x p.1.1) ⊆ U := by
    intro p hp
    obtain ⟨ht,hw'⟩ := mem_filter.mp hp
    have hi := (mem_filter.mp ht).2.1
    have hq := outside_high d hs hx C a p.1 hi hw'
    have lift (F : Finset (FlowVertex d)) (h : p.1 ∈ a.componentStarUnion d P F) :
        p ∈ a.matchingPairsForRoots d P x z C F := by
      obtain ⟨r,hr,hi⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨ht,(mem_filter.mp hi).2⟩⟩
    simp only [U, mem_union]
    by_cases hall : p.1 ∈ a.allocatedLeafHeads d P x z C
    · simp only [GatedDrops.allocatedLeafHeads,mem_union] at hall
      rcases hall with (((((((h|h)|h)|h)|h)|h)|h)|h)|h
      · have hh : p ∈ A := mem_filter.mpr ⟨ht,h⟩
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hh)))))))
      · exact (no_K d C P a p.1 hi h).elim
      · have hh : p ∈ M := by
          rcases mem_union.mp h with h|h
          · obtain ⟨q,hq',he⟩ := mem_image.mp h
            have heq := fixedMatchingStarPairs_fst_injective d x z C
              (a.matchingPairsForRoots_subset d P x z C _ hq') ht he
            exact heq ▸ hq'
          · obtain ⟨q,hq',he⟩ := mem_image.mp h
            exact (disjoint_left.mp (fixedMatchingStarPairs_endpoints_disjoint d x z C)
              (mem_image.mpr ⟨p,ht,rfl⟩)
              (mem_image.mpr ⟨q,a.matchingPairsForRoots_subset d P x z C _ hq',he⟩)).elim
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))
      · have hh : p ∈ L := lift _ h
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))
      · have hh : p ∈ S := lift _ h
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))
      · have hh : p ∈ E1 := lift _ h
        exact (Or.inl (Or.inl (Or.inl (Or.inr hh))))
      · have hh : p ∈ B := lift _ h
        exact (Or.inl (Or.inl (Or.inr hh)))
      · have hh : p ∈ D := lift _ h
        exact (Or.inl (Or.inr hh))

      · obtain ⟨r,hr,hh⟩ := mem_biUnion.mp (lift _ h)
        rw [(mem_filter.mp hr).2.2.2] at hh
        exact (notMem_empty _ hh).elim
    · exact Or.inr (mem_filter.mpr ⟨ht,hall,hq⟩)
  have he : (∑ p ∈ T.filter (fun p => 0 < weight d x p.1.1), fee d x p) =
      (41/519)*totalH d C := by
    rw [fee_total d hs hx hn hb Z C]
    apply sum_subset (filter_subset _ _)
    intro p hp h
    have hh : weight d x p.1.1 ≤ 0 := le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hp,h'⟩))
    unfold fee
    rw [le_antisymm hh (le_max_right _ _), mul_zero]
  have hu := sum_le_sum_of_subset_of_nonneg hsub (f:=fee d x) (fun p _ _ => fee_nonneg d x p)
  rw [he] at hu
  have hf (F : Finset (FlowVertex d)) :
      (∑ p ∈ a.matchingPairsForRoots d P x z C F, fee d x p) =
        ∑ r ∈ F, ∑ p ∈ a.matchingPairsAt d P x z C r, fee d x p :=
    sum_biUnion (fun r (_ : r ∈ F) s (_ : s ∈ F) h => a.matchingPairsAt_disjoint d P x z C r s h)
  have ha := fee_paid d hs hx hb hn hw C I
  change (∑ p ∈ A, fee d x p) ≤ _ at ha
  unfold leafFee
  have hu0 := fee_union d x (A) M
  have hu1 := fee_union d x (A ∪ M) L
  have hu2 := fee_union d x (A ∪ M ∪ L) S
  have hu3 := fee_union d x (A ∪ M ∪ L ∪ S) E1
  have hu4 := fee_union d x (A ∪ M ∪ L ∪ S ∪ E1) B
  have hu5 := fee_union d x (A ∪ M ∪ L ∪ S ∪ E1 ∪ B) D
  have hu6 := fee_union d x (A ∪ M ∪ L ∪ S ∪ E1 ∪ B ∪ D) J
  have hf0 := hf (a.largeRemainingLeafRoots d P x z C)
  have hf1 := hf (a.solePairLeafRoots d P x z C)
  have hf2 := hf (a.oneExtraBackLeafRoots d P x z C)
  have hf3 := hf (a.twoBackSingleLeafRoots d P x z C)
  have hf4 := hf (a.twoBackTwoHeadLeafRoots d P x z C)
  unfold fee at *
  linarith only [ha,hu,hu0,hu1,hu2,hu3,hu4,hu5,hu6,hf0,hf1,hf2,hf3,hf4]
end TSP.Charged
