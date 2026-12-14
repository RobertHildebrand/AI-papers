import TSP.Improvements20261105.PairSourcePacking
import TSP.Improvements20261105.MatchingStarPairOwners
import TSP.Improvements20261105.KLeafOwners
import TSP.LeafGain
namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
set_option maxHeartbeats 5000000
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable {G : Graph V E} (d : DFSData G) {x z : E → ℝ}

theorem no_K (C : Cover d x z) (P : GatePlan d) (a : GatedDrops d) (i : d.StarIndex)
    (hi : i.1 ∈ C.matching) : i ∉ pairStarHeads d (a.KLeafPairs d P x z C) := by
  intro hh
  apply disjoint_left.mp (KUnmatchedOrigins_no_matching_budget d x z (415/2) (704/5) 60 C)
    _ (mem_union.mpr (Or.inl (mem_image.mpr ⟨i.1,hi,rfl⟩)))
  rcases mem_union.mp hh with h|h
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨_,(mem_filter.mp (mem_filter.mp hp).1).2.1,rfl⟩))
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have hq := (mem_filter.mp (mem_filter.mp hp).1).2
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_,hq.1,hq.2⟩))

abbrev Cell := d.StarIndex × d.StarIndex

noncomputable def fee (x : E → ℝ) (p : Cell d) : ℝ := (41/519)*weight d x p.1.1

theorem fee_nonneg (x : E → ℝ) (p : Cell d) : 0 ≤ fee d x p :=
  mul_nonneg (by norm_num) (le_max_right _ _)

theorem fee_subset (C : Cover d x z) (J : Finset (Cell d)) (hJ : J ⊆ fixedMatchingStarPairs d x z C)
    (g : d.tree.Child → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ p ∈ J, g p.1.1) ≤ ∑ i ∈ C.matching, g i := by
  let b : Cell d → d.tree.Child := fun p => p.1.1
  have hi : Set.InjOn b J := fun p hp q hq he =>
    fixedMatchingStarPairs_fst_injective d x z C (hJ hp) (hJ hq) (Subtype.ext he)
  have hsub : J.image b ⊆ C.matching := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (hJ hp)).2.1
  have hh := sum_le_sum_of_subset_of_nonneg hsub (f:=g) (fun i _ _ => hg i)
  rw [sum_image hi] at hh
  exact hh

theorem fee_total (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V)
    (hb : ∀ e, x e ≤ 1) {x₀ : E → ℝ} (Z : Projection d x₀ x z) (C : Cover d x z) :
    (41/519)*totalH d C = ∑ p ∈ fixedMatchingStarPairs d x z C, fee d x p := by
  let b : Cell d → d.tree.Child := fun p => p.1.1
  have hi : Set.InjOn b (fixedMatchingStarPairs d x z C) := fun p hp q hq he =>
    fixedMatchingStarPairs_fst_injective d x z C hp hq (Subtype.ext he)
  have he : (fixedMatchingStarPairs d x z C).image b = C.matching := by
    ext v
    exact mem_image.trans ⟨fun ⟨p,hp,e⟩ => e ▸ (mem_filter.mp hp).2.1,
      fixedMatchingStarPair_exists d hs x z hx hn hb Z.mass C v⟩
  unfold totalH fee
  rw [← he, sum_image hi, mul_sum]

theorem fee_paid (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    (hn : 2 ≤ Fintype.card V) (hw : Winner d x) (C : Cover d x z) (I : Finset d.StarIndex) :
    (∑ p ∈ (fixedMatchingStarPairs d x z C).filter (fun p => p.1 ∈ I), fee d x p) ≤
       4*∑ i ∈ I, backs d i.1 := by
  let J := (fixedMatchingStarPairs d x z C).filter (fun p => p.1 ∈ I)
  have hi : Set.InjOn Prod.fst J := fun p hp q hq he =>
    fixedMatchingStarPairs_fst_injective d x z C (mem_filter.mp hp).1 (mem_filter.mp hq).1 he
  have hsub : J.image Prod.fst ⊆ I := by
    intro i hii
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hii
    exact (mem_filter.mp hp).2
  have hu := sum_le_sum_of_subset_of_nonneg hsub (f:=fun i => backs d i.1)
    (fun i _ _ => Nat.cast_nonneg _)
  rw [sum_image hi] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hl := C.link_subset (mem_filter.mp (mem_filter.mp hp).1).2.1
  have ht : 2 ≤ backs d p.1.1 := by
    unfold backs
    exact_mod_cast surviving_positive_two_backs d x hx hn hb _ (mem_filter.mp hl).2.2.1
  unfold fee
  linarith only [link_price d hs hx hb hw _ hl,ht]
end TSP.Charged
