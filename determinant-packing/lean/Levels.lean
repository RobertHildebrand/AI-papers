import Radial
import Mathlib.Analysis.SpecialFunctions.Exp
open Finset Real
namespace Radial
variable {α : Type}

/-- A finite summation argument replacing integration against the thresholds.
Every nonempty subset is tested at its own least height. -/
theorem levels (F : Finset α) (w t : α → ℝ) (l T C : ℝ)
    (hl : 0 ≤ l) (hT : 0 ≤ T) (hc : 0 ≤ C)
    (rangeT : ∀ x ∈ F, 0 ≤ t x ∧ t x ≤ T)
    (test : ∀ G : Finset α, G ⊆ F → ∀ z : ℝ, 0 ≤ z → (∀ x ∈ G, z ≤ t x) →
        ∀ x ∈ G, (G.card : ℝ)*w x ≤ C * exp (l*(t x-z))) :
    ∑ x ∈ F, w x ≤ C * (1+l*T) := by
  classical
  let disc := fun z x => w x / exp (l*(t x-z))
  have single (G : Finset α) (sub : G ⊆ F) (z : ℝ) (hz : 0 ≤ z)
      (lo : ∀ x ∈ G, z ≤ t x) : ∑ x ∈ G, disc z x ≤ C :=
    nested G w _ C hc (test G sub z hz lo) (fun _ _ => exp_pos _)
  have rest (G : Finset α) : ∀ a : ℝ, G ⊆ F → 0 ≤ a → a ≤ T →
      (∀ x ∈ G, a ≤ t x) → ∑ x ∈ G, (w x - disc a x) ≤ C*l*(T-a) := by
    induction G using Finset.strongInductionOn with
    | _ G ih =>
      intro a sub ha hat lo
      rcases G.eq_empty_or_nonempty with rfl | nh
      · rw [sum_empty]; exact mul_nonneg (mul_nonneg hc hl) (sub_nonneg.mpr hat)
      obtain ⟨p,hp,hmin⟩ := exists_min_image G t nh
      have r := rangeT p (sub hp)
      have h := ih (G.erase p) (erase_ssubset hp) (t p) ((erase_subset _ _).trans sub)
        r.1 r.2 (fun x hx => hmin x (mem_erase.mp hx).2)
      have atp : ∑ x ∈ G, (w x - disc (t p) x) ≤ C*l*(T-t p) := by
        rw [← sum_erase_add _ _ hp,show w p - disc (t p) p = 0 by simp [disc],add_zero]
        exact h
      have hda : 0 ≤ l*(t p-a) := mul_nonneg hl (sub_nonneg.mpr (lo p hp))
      let d := exp (-(l*(t p-a)))
      have small : 0 ≤ 1-d := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hda))
      have big : 1-d ≤ l*(t p-a) := by
        unfold d; linarith [Real.add_one_le_exp (-(l*(t p-a)))]
      have step (x : α) : disc a x = d * disc (t p) x := by
        unfold disc d
        rw [div_eq_mul_inv,div_eq_mul_inv,← exp_neg,← exp_neg,mul_left_comm,← exp_add]
        congr 2
        ring
      have diff : ∑ x ∈ G, (disc (t p) x - disc a x) ≤ l*(t p-a)*C := by
        simp_rw [step,← one_sub_mul,← mul_sum]
        exact (mul_le_mul_of_nonneg_left (single G sub _ r.1 hmin) small).trans
          (mul_le_mul_of_nonneg_right big hc)
      rw [sum_sub_distrib] at atp diff ⊢
      linarith
  have lo (x) (hx : x ∈ F) := (rangeT x hx).1
  have h := rest F 0 (fun _ hx => hx) le_rfl hT lo
  rw [sum_sub_distrib] at h
  linarith [single F (fun _ hx => hx) 0 le_rfl lo]

/-- The polynomial packing estimate directly implies the pointwise radial bound. -/
theorem polynomial (F : Finset α) (w t : α → ℝ) (n : ℕ) (b T K : ℝ)
    (hb : 0 < b) (hT : 0 ≤ T) (hk : 0 ≤ K)
    (rangeT : ∀ x ∈ F, 0 ≤ t x ∧ t x ≤ T)
    (pack : ∀ G : Finset α, G ⊆ F → ∀ z : ℝ, 0 ≤ z → (∀ x ∈ G, z ≤ t x) →
        ∀ x ∈ G, (G.card : ℝ)*w x ≤ (b+2*(t x-z))^n * K) :
    ∑ x ∈ F, w x ≤ b^n*K*(1+(2*n/b)*T) := by
  apply levels F w t (2*n/b) T _ (by positivity) hT (by positivity) rangeT
  intro G sub z hz lo x hx
  have ht := sub_nonneg.mpr (lo x hx)
  let u := 2*(t x-z)/b
  have H : b+2*(t x-z) ≤ b*exp u := by
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp u) hb.le
    exact le_trans (le_of_eq (by unfold u; field_simp; ring)) hh
  refine (pack G sub z hz lo x hx).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) H n) hk).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  rw [show (n:ℝ)*u = 2*n/b*(t x-z) by unfold u; ring]
  ring
#print axioms levels
#print axioms polynomial
end Radial
