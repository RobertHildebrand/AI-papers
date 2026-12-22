import Coverage
import SignCount
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {T N E J L : Type} [Fintype T] [Fintype N] [Fintype E] [Fintype J] [Fintype L]
set_option maxHeartbeats 2000000
theorem forced_gen (x : N → ℝ) (w : E → N → ℝ) (c : T → N → ℤ) (t : T → ℝ)
    (S : Finset E) (ht : x + ∑ i ∈ S, w i ∈ optimal (zpts x w) c t) (i : E) :
    (i ∈ S → 0 ≤ evalObj c t (w i)) ∧ (i ∉ S → evalObj c t (w i) ≤ 0) := by
  have le (R : Finset E) : evalObj c t (x + ∑ j ∈ R, w j) ≤
      evalObj c t (x + ∑ j ∈ S, w j) :=
    ht.2 _ (gen_mem (show x + ∑ j ∈ R, w j ∈ zpts x w from mem_image.mpr ⟨R,mem_univ _,rfl⟩))
  constructor
  · intro hi
    have h := le (S.erase i)
    rw [← add_sum_erase _ w hi] at h
    simp only [map_add] at h
    linarith
  · intro hi
    have h := le (insert i S)
    rw [sum_insert hi] at h
    simp only [map_add] at h
    linarith

theorem chamber_count (x : N → ℝ) (w : E → N → ℝ) (c : T → N → ℤ)
    {D : Set (T → ℝ)} {a : L → J → ℝ} {b : L → ℝ} (g : (T → ℝ) → J → ℝ)
    (hd : Convex ℝ D) (hc : Convex ℝ (g '' D))
    (proper : ∀ i, ∃ y ∈ g '' D, side a b y i ≠ 0)
    (walls : ∀ t ∈ D, ∀ u ∈ D, (∃ j, evalObj c t (w j)*evalObj c u (w j) < 0) ↔
      ∃ i, side a b (g t) i * side a b (g u) i < 0) :
    (criticalRegions (zpts x w) c D).ncard = (signs a b (g '' D)).card := by
  have hn : (zpts x w).Nonempty := univ_nonempty.image _
  apply le_antisymm
  · apply wall_signs hn g (Set.mapsTo_image _ _) hc proper
    intro t ht u hu h
    exact (walls t ht u hu).mp (zono_cross x w c t u h)
  let C := signs a b (g '' D)
  have rep (S) (hs : S ∈ C) : ∃ t ∈ D, ∀ i,
      (i ∈ S → 0 < side a b (g t) i) ∧ (i ∉ S → side a b (g t) i < 0) := by
    obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := (mem_filter.mp hs).2
    exact ⟨t,ht,he⟩
  choose! t ht he using rep
  choose! F hf sub using fun S hs => region_cover hn c hd (ht S hs)
  rw [regions_equal,← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn F (fun S h => hf S h) _ (critical_finite hn c D)
  intro S hs R hr eq
  obtain ⟨_,_,_,z,hz,h⟩ := critical_rep hn (hf S hs)
  have h1 := sub S hs h
  have h2 := sub R hr (eq ▸ h)
  obtain ⟨W,_,rfl⟩ := mem_image.mp hz
  have no : ¬∃ j, evalObj c (t S) (w j)*evalObj c (t R) (w j) < 0 := by
    rintro ⟨j,hj⟩
    have l := forced_gen x w c (t S) W h1 j
    have r := forced_gen x w c (t R) W h2 j
    by_cases k : j ∈ W
    · exact hj.not_ge (mul_nonneg (l.1 k) (r.1 k))
    exact hj.not_ge (mul_nonneg_of_nonpos_of_nonpos (l.2 k) (r.2 k))
  have same := mt (walls _ (ht S hs) _ (ht R hr)).mpr no
  ext i
  constructor
  · intro hi
    by_contra h'
    exact same ⟨i,mul_neg_of_pos_of_neg ((he S hs i).1 hi) ((he R hr i).2 h')⟩
  · intro hi
    by_contra h'
    exact same ⟨i,mul_neg_of_neg_of_pos ((he S hs i).2 h') ((he R hr i).1 hi)⟩
end Grid
