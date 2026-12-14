import Mathlib
namespace JointCuts

/-- The positive derivative appearing in the scalar ordering argument. -/
theorem log_growth_derivative_positive (x : ℝ) (hx : 0<x) :
    0 < Real.log (1+1/x)-1/(x+1) := by
  have hinv : 0 < 1/x := by positivity
  have hy : 1 < 1+1/x := by linarith
  have hp : 0 < (1+1/x)⁻¹ := by positivity
  have hn : (1+1/x)⁻¹ ≠ 1 := by
    intro h
    have := inv_eq_one.mp h
    linarith
  have hl := Real.log_lt_sub_one_of_pos hp hn
  rw [Real.log_inv] at hl
  have heq : (1+1/x)⁻¹ = x/(x+1) := by field_simp
  rw [heq] at hl
  have heq2 : x/(x+1)-1 = -(1/(x+1)) := by field_simp; ring
  rw [heq2] at hl
  linarith

theorem log_growth_derivative (x : ℝ) (hx : 0<x) :
    HasDerivAt (fun t : ℝ => t*Real.log (1+1/t))
      (Real.log (1+1/x)-1/(x+1)) x := by
  have hpos : 1+1/x ≠ 0 := by positivity
  have hh := (hasDerivAt_id x).mul
    (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_const x (1 : ℝ)).div
      (hasDerivAt_id x) (ne_of_gt hx))).log hpos)
  have hxne : x ≠ 0 := ne_of_gt hx
  have hx1 : x+1 ≠ 0 := by positivity
  convert hh using 1
  all_goals try dsimp
  all_goals try rfl
  all_goals try field_simp
  all_goals ring

theorem log_growth_strictMono : StrictMonoOn (fun t : ℝ => t*Real.log (1+1/t)) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (log_growth_derivative x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx0 : 0<x := (interior_subset hx)
    rw [(log_growth_derivative x hx0).deriv]
    exact log_growth_derivative_positive x hx0

/-- Strict growth of b(n)=(1+1/n)^n, as used to order the cut-volume formulas. -/
theorem discrete_growth_strict (j k : ℕ) (hj : 0<j) (hjk : j<k) :
    (1+1/(j : ℝ))^j < (1+1/(k : ℝ))^k := by
  have hj0 : (0 : ℝ)<j := by exact_mod_cast hj
  have hk0 : (0 : ℝ)<k := by exact_mod_cast (lt_trans hj hjk)
  have hh := log_growth_strictMono hj0 hk0 (by exact_mod_cast hjk)
  have hpj : (0 : ℝ)<1+1/(j : ℝ) := by positivity
  have hpk : (0 : ℝ)<1+1/(k : ℝ) := by positivity
  apply (Real.log_lt_log_iff (pow_pos hpj _) (pow_pos hpk _)).mp
  simpa [Real.log_pow] using hh


noncomputable def factorialPower (n : ℕ) : ℝ := (n : ℝ)^n/n.factorial

theorem factorialPower_step (n : ℕ) (hn : 0<n) :
    factorialPower (n+1) = factorialPower n*(1+1/(n : ℝ))^n := by
  unfold factorialPower
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hnp : (n : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hsum : 1+1/(n : ℝ) = ((n : ℝ)+1)/n := by field_simp
  rw [hsum, div_pow]
  field_simp

/-- Adjacent cut-volume scalar formulas strictly decrease before the midpoint. -/
theorem adjacent_factorial_product_decrease (j n : ℕ) (hj : 0<j) (hjn : j<n) :
    factorialPower (j+1)*factorialPower n < factorialPower j*factorialPower (n+1) := by
  have hn : 0<n := lt_trans hj hjn
  have hpos : 0<factorialPower j*factorialPower n := by
    unfold factorialPower
    positivity
  have hh := mul_lt_mul_of_pos_left (discrete_growth_strict j n hj hjn) hpos
  rw [factorialPower_step j hj, factorialPower_step n hn]
  nlinarith

#print axioms adjacent_factorial_product_decrease
#print axioms discrete_growth_strict
end JointCuts
