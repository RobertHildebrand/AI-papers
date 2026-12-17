import Imports
open Finset
namespace Radial

/-- Cancellation at one objective and threshold after applying the geometric
packing inequality. The exponential multiplier can be any nonnegative factor. -/
theorem nested {α : Type} (F : Finset α) (weight factor : α → ℝ) (C : ℝ)
    (c : 0 ≤ C)
    (packing : ∀ x ∈ F, F.card * weight x ≤ C * factor x)
    (inv : ∀ x ∈ F, 0 < factor x) :
    ∑ x ∈ F, weight x / factor x ≤ C := by
  rcases F.eq_empty_or_nonempty with rfl | hn
  · simpa using c
  have cp : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hn
  apply le_of_mul_le_mul_left _ cp
  rw [mul_sum]
  have H := sum_le_card_nsmul F (fun x => (F.card : ℝ) * (weight x / factor x)) C
    (fun x hx => by rw [← mul_div_assoc, div_le_iff₀ (inv x hx)]; exact packing x hx)
  simpa only [nsmul_eq_mul] using H

theorem radial_max (r : ℝ) : r * (3-2*r) ≤ 9/8 := by nlinarith [sq_nonneg (4*r-3)]
theorem radial_majorant (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1) :
    n * r^(n-1) * ((3-2*r)^n + 2*n*(1-r)*(3-2*r)^(n-1)) ≤
    3*n*(n+1)*(9/8:ℝ)^(n-1) := by
  have b : 0 ≤ 3-2*r := by linarith
  have H := pow_le_pow_left₀ (mul_nonneg lo b) (radial_max r) (n-1)
  have K : 3-2*r + 2*n*(1-r) ≤ 3*((n:ℝ)+1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) lo]
  calc
    _ = n * (3-2*r + 2*n*(1-r)) * (r*(3-2*r))^(n-1) := by
      have E : (3-2*r)^n = (3-2*r)^(n-1) * (3-2*r) := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [E, mul_pow]
      ring
    _ ≤ (n:ℝ) * (3*(n+1)) * (9/8:ℝ)^(n-1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left K (by positivity)) H
        (pow_nonneg (mul_nonneg lo b) _) (by positivity)
    _ = _ := by ring
#print axioms nested
#print axioms radial_majorant
end Radial
