import Mathlib

namespace JointCuts

/-- Rational distance bounds; identification with cut distances is separate. -/
theorem three_distance_lower_bounds (q : ℝ) (hq : 61 ≤ q) :
    (q-1/8)/12 < q^2*(q-3)/(12*(q-1)*(q-2)) ∧
    (q-1/8)/9 < q^2*(q-4)/(9*(q-1)*(q-3)) ∧
    5*(q-1/8)/36 < 5*q^2*(q-5)/(36*(q-2)*(q-3)) := by
  have h1 : 0 < q-1 := by linarith
  have h2 : 0 < q-2 := by linarith
  have h3 : 0 < q-3 := by linarith
  have hsq : 0 ≤ (q-61)^2 := sq_nonneg _
  constructor
  · apply (lt_div_iff₀ (by positivity : 0 < 12*(q-1)*(q-2))).mpr
    nlinarith
  constructor
  · apply (lt_div_iff₀ (by positivity : 0 < 9*(q-1)*(q-3))).mpr
    nlinarith
  · apply (lt_div_iff₀ (by positivity : 0 < 36*(q-2)*(q-3))).mpr
    nlinarith

/-- Integer inequality behind the Gaussian-to-geometric tail bound. -/
theorem gaussian_integer_exponent (d : ℕ) (hd : 1 ≤ d) :
    1 + 3*((d : ℝ)-1) ≤ (d : ℝ)^2 := by
  rcases eq_or_lt_of_le hd with h | h
  · subst d; norm_num
  · have : (2 : ℝ) ≤ d := by exact_mod_cast h
    nlinarith [sq_nonneg ((d : ℝ)-2)]

/-- Scalar error estimate shared by both uniform additivity theorems. -/
theorem uniform_relative_error (S H U B δ : ℝ) (hS : 0 < S)
    (hSH : S ≤ H) (hHB : H ≤ B*S) (hUH : U ≤ H)
    (hdef : H-U ≤ H*δ) (hδ : 0 ≤ δ) :
    |U/S-1| ≤ (B-1)+B*δ := by
  have hb : 1 ≤ B := by nlinarith
  have hmul : H*δ ≤ (B*S)*δ := mul_le_mul_of_nonneg_right hHB hδ
  rw [abs_le]
  constructor
  · have : (1-((B-1)+B*δ))*S ≤ U := by nlinarith
    have := (le_div_iff₀ hS).mpr this
    linarith
  · have : U/S ≤ B := (div_le_iff₀ hS).mpr (le_trans hUH hHB)
    nlinarith

/-- Threshold converting the sawtooth estimate into mean separation 1/24. -/
theorem fourier_separation_threshold (q K : ℝ) (hK : 0 < K)
    (hq : 384*K ≤ q) : 1/24 ≤ 1/12-16*K/q := by
  have hp : 0 < q := by linarith
  have : 16*K/q ≤ 1/24 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

/-- The two exceptional constraints give the displayed edge interval. -/
theorem modified_three_interval (t α : ℝ) (ht : 0 < t) :
    (2*α ≥ (t-1)/t ∧ 2*(1-α) ≥ α) ↔
    ((t-1)/(2*t) ≤ α ∧ α ≤ 2/3) := by
  have h : (t-1)/t = 2*((t-1)/(2*t)) := by field_simp
  rw [h]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- Ratio of exceptional coefficient products at the two edge endpoints. -/
theorem modified_three_product_ratio (t : ℝ) (ht : 1 < t) :
    (((t-1)/(2*t))*(1-(t-1)/(2*t)))/(2/9) =
      (t^2-1)*9/(8*t^2) ∧
    (2/9)/(((t-1)/(2*t))*(1-(t-1)/(2*t))) =
      8*t^2/(9*(t^2-1)) := by
  have ht0 : t ≠ 0 := by linarith
  have htm : t-1 ≠ 0 := by linarith
  have htp : t+1 ≠ 0 := by linarith
  have hts : t^2-1 ≠ 0 := by nlinarith
  have hpt : 1+t ≠ 0 := by linarith
  have hp : ((t-1)/(2*t))*(1-(t-1)/(2*t)) = (t^2-1)/(4*t^2) := by
    field_simp
    <;> ring
  rw [hp]
  constructor <;> field_simp [ht0, hts] <;> ring

/-- Comparison of scalar limits, with the elementary bound on e explicit. -/
theorem modified_three_limit_comparison (e : ℝ) (he : 8/3 < e) :
    32/(3*e^3) < 4/e^2 ∧ 4/e^2 < 9/(2*e^2) := by
  have hp : 0 < e := by linarith
  constructor
  · apply (div_lt_div_iff₀ (by positivity : 0 < 3*e^3) (by positivity : 0 < e^2)).mpr
    nlinarith [mul_pos (by nlinarith : 0 < 3*e-8) (sq_pos_of_pos hp)]
  · apply (div_lt_div_iff₀ (by positivity : 0 < e^2) (by positivity : 0 < 2*e^2)).mpr
    nlinarith [sq_pos_of_pos hp]

/-- The comparison at the actual exponential constant, with no extra assumption. -/
theorem modified_three_exp_comparison :
    32/(3*(Real.exp 1)^3) < 4/(Real.exp 1)^2 ∧
    4/(Real.exp 1)^2 < 9/(2*(Real.exp 1)^2) := by
  apply modified_three_limit_comparison
  linarith [Real.exp_one_gt_d9]

end JointCuts
