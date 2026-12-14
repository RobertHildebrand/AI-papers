import Mathlib
open Filter
open scoped Topology
namespace JointCuts

/-- The power term governing fixed-multiplier volume ratios. -/
theorem shifted_power_limit (r : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ)/((n : ℝ)+r))^n) atTop (𝓝 (Real.exp (-r))) := by
  have hh := (Real.tendsto_one_add_div_pow_exp r).inv₀ (Real.exp_ne_zero r)
  rw [← Real.exp_neg] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [← inv_pow]
  congr 1
  field_simp

/-- The scalar second-cut formula has the limit claimed in Corollary 4.3. -/
theorem second_cut_formula_limit :
    Tendsto (fun n : ℕ => 2*((n : ℝ)/((n : ℝ)+1))^n)
      atTop (𝓝 (2/Real.exp 1)) := by
  have hh := (shifted_power_limit 1).const_mul 2
  simpa [Real.exp_neg, div_eq_mul_inv] using hh

/-- Exponentially small overlap is negligible in a normalized union limit.
The input sequences must still be connected to geometric volumes separately. -/
theorem union_limit_of_overlap_bound (R I : ℕ → ℝ) (c C ρ : ℝ)
    (hR : Tendsto R atTop (𝓝 c)) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hI : ∀ n, 0 ≤ I n) (hbound : ∀ n, I n ≤ C*ρ^n) :
    Tendsto (fun n => 1+R n-I n) atTop (𝓝 (1+c)) := by
  have hp : Tendsto (fun n : ℕ => C*ρ^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1).const_mul C
  have hi : Tendsto I atTop (𝓝 0) := squeeze_zero hI hbound hp
  simpa using (tendsto_const_nhds.add hR).sub hi

/-- Positivity of the explicit exponential rate in Theorem 4.2. -/
theorem overlap_rate_positive : 0 < (1/2 : ℝ)*Real.log 3-(2/3 : ℝ)*Real.log 2 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 16) (by norm_num : (16 : ℝ) < 27)
  have h16 : Real.log (16 : ℝ) = 4*Real.log 2 := by
    rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  have h27 : Real.log (27 : ℝ) = 3*Real.log 3 := by
    rw [show (27 : ℝ) = 3^3 by norm_num, Real.log_pow]
    norm_num
  rw [h16, h27] at h
  linarith

#print axioms overlap_rate_positive
#print axioms shifted_power_limit
#print axioms second_cut_formula_limit
#print axioms union_limit_of_overlap_bound
end JointCuts
