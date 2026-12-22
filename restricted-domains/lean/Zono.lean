import Wall
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {L J N T E : Type} [Fintype L] [Fintype J] [Fintype N] [Fintype T] [Fintype E]
theorem active_count (a : L → J → ℝ) (b : L → ℝ) (U : Set (J → ℝ)) :
    (active a b U).card ≤ ∑ k ∈ range (Fintype.card J + 1), (Fintype.card L).choose k := by
  let R := range (Fintype.card J + 1)
  have hs : active a b U ⊆ R.biUnion (fun i => powersetCard i (univ : Finset L)) := by
    intro S hS
    have li := (mem_filter.mp hS).2.1
    have hc : S.card ≤ Fintype.card J := by
      simpa using li.fintype_card_le_finrank
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le hc),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  exact (card_le_card hs).trans ((card_biUnion_le).trans (by simp [R]))

def zpts (x : N → ℝ) (w : E → N → ℝ) : Finset (N → ℝ) :=
  univ.image fun S : Finset E => x + ∑ i ∈ S, w i

theorem zopt (x : N → ℝ) (w : E → N → ℝ) (c : T → N → ℤ) (t : T → ℝ)
    (S : Finset E) (hp : ∀ i ∈ S, 0 ≤ evalObj c t (w i))
    (hn : ∀ i ∉ S, evalObj c t (w i) ≤ 0) :
    x + ∑ i ∈ S, w i ∈ optimal (zpts x w) c t := by
  have hm : x + ∑ i ∈ S, w i ∈ zpts x w := mem_image.mpr ⟨S,mem_univ _,rfl⟩
  refine ⟨gen_mem hm,(opt_hull _ _ _ ?_).1⟩
  intro y hy
  obtain ⟨R,_,rfl⟩ := mem_image.mp (show y ∈ zpts x w from hy)
  rw [map_add,map_add,map_sum,map_sum]
  apply add_le_add_right
  rw [← sum_inter_add_sum_diff R S,← sum_inter_add_sum_diff S R,inter_comm R S]
  exact add_le_add_right ((sum_nonpos fun i hi => hn i (mem_sdiff.mp hi).2).trans
    (sum_nonneg fun i hi => hp i (mem_sdiff.mp hi).1)) _

theorem zono_cross (x : N → ℝ) (w : E → N → ℝ) (c : T → N → ℤ) (t u : T → ℝ)
    (h : Disjoint (optimal (zpts x w) c t) (optimal (zpts x w) c u)) :
    ∃ i, evalObj c t (w i) * evalObj c u (w i) < 0 := by
  by_contra! h0
  let S := univ.filter fun i => 0 < evalObj c t (w i) ∨ 0 < evalObj c u (w i)
  apply Set.disjoint_left.mp h (zopt x w c t S ?_ ?_) (zopt x w c u S ?_ ?_)
  · intro i hi
    rcases (mem_filter.mp hi).2 with a|a
    · exact a.le
    exact nonneg_of_mul_nonneg_left (h0 i) a
  · intro i hi; exact le_of_not_gt fun e => hi (mem_filter.mpr ⟨mem_univ _,Or.inl e⟩)
  · intro i hi
    rcases (mem_filter.mp hi).2 with a|a
    · exact nonneg_of_mul_nonneg_right (h0 i) a
    exact a.le
  · intro i hi; exact le_of_not_gt fun e => hi (mem_filter.mpr ⟨mem_univ _,Or.inr e⟩)

theorem mw3_refined (x : N → ℝ) (w : E → N → ℝ) (c : T → N → ℤ)
    {D : Set (T → ℝ)} {U : Set (J → ℝ)} {a : L → J → ℝ} {b : L → ℝ}
    (g : (T → ℝ) → J → ℝ) (hg : Set.MapsTo g D U) (hc : Convex ℝ U)
    (proper : ∀ i, ∃ y ∈ U, side a b y i ≠ 0)
    (walls : ∀ t ∈ D, ∀ u ∈ D, ∀ j, evalObj c t (w j)*evalObj c u (w j) < 0 →
      ∃ i, side a b (g t) i * side a b (g u) i < 0) :
    (criticalRegions (zpts x w) c D).ncard ≤ (active a b U).card := by
  apply wall_bound (univ_nonempty.image _) g hg hc proper
  intro t ht u hu hd
  obtain ⟨j,hj⟩ := zono_cross x w c t u hd
  exact walls t ht u hu j hj
end Grid
