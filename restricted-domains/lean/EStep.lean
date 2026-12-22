import EPivot
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 2100000
variable {J : Type} [Fintype J]

theorem witness_term (a : J → ℝ) (h : 0 < |∑ i, a i|) :
    ∃ i, a i ≠ 0 ∧ |∑ i, a i| ≤ Fintype.card J * |a i| := by
  have hn : (univ : Finset J).Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty,abs_zero] at h
    exact lt_irrefl _ h
  obtain ⟨i,_,mx⟩ := exists_max_image univ (fun j => |a j|) hn
  have hi := (abs_sum_le_sum_abs a univ).trans (sum_le_sum mx)
  rw [sum_const,card_univ,nsmul_eq_mul] at hi
  refine ⟨i,?_,hi⟩
  intro e
  rw [e,abs_zero,mul_zero] at hi
  exact h.not_ge hi

theorem coefficient_step (p w q : J → ℕ) (G E L : J → J → ℝ)
    (s r : J → ℝ) (B : ℝ) (hb : 0 < B)
    (hg : ∀ i k, 0 ≤ G i k) (rg : ∀ i, ∃ k, q k = w i ∧ 1 ≤ G i k)
    (he : ∀ i k, |E i k| ≤ B ∧ (E i k ≠ 0 → q k ≤ p i))
    (hl : ∀ h i, |L h i| ≤ B ∧ (L h i ≠ 0 → w i ≤ w h))
    (hr : ∀ i, 0 < r i) (hs : ∀ i, s i = ∑ h, L h i*r h)
    (ht : ∀ k, ∑ h, G h k*r h = ∑ j, E j k*s j)
    (i : J) :
    ∃ j, w i ≤ p j ∧ 0 < |s j| ∧ |s i| ≤ ((Fintype.card J:ℝ)*B)^2 * |s j| := by
  let S := univ.filter fun h => w i ≤ w h
  obtain ⟨h,hh,mx⟩ := exists_max_image S r ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have bd (u : J) (_ : u ∈ univ) : |L u i*r u| ≤ B*r h := by
    by_cases e : L u i = 0
    · rw [e,zero_mul,abs_zero];exact mul_nonneg hb.le (hr h).le
    rw [abs_mul,abs_of_pos (hr u)]
    exact mul_le_mul (hl u i).1 (mx u (mem_filter.mpr ⟨mem_univ _,(hl u i).2 e⟩)) (hr u).le hb.le
  have ub : |s i| ≤ (Fintype.card J:ℝ)*(B*r h) := by
    rw [hs]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (abs_sum_le_sum_abs (fun u => L u i*r u) univ).trans (sum_le_sum bd)
  obtain ⟨k,ek,gk⟩ := rg h
  have lo : r h ≤ ∑ j, E j k*s j := by
    rw [← ht]
    apply (le_mul_of_one_le_left (hr h).le gk).trans
    exact single_le_sum (f:=fun u => G u k*r u) (fun u _ => mul_nonneg (hg u k) (hr u).le) (mem_univ h)
  have pos := (hr h).trans_le lo
  obtain ⟨j,ne,le⟩ := witness_term (fun j => E j k*s j) (pos.trans_le (le_abs_self _))
  have ej : E j k ≠ 0 := left_ne_zero_of_mul ne
  refine ⟨j,((mem_filter.mp hh).2.trans ek.ge).trans ((he j k).2 ej),
    abs_pos.mpr (right_ne_zero_of_mul ne),?_⟩
  have rh : r h ≤ (Fintype.card J:ℝ)*(B* |s j|) := by
    rw [abs_mul] at le
    exact (lo.trans (le_abs_self _)).trans (le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (he j k).1 (abs_nonneg _)) (by positivity)))
  apply ub.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rh hb.le)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card J))).trans
  exact le_of_eq (by ring)
end Sector
