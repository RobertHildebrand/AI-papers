import Products
import Limits
open Filter
open scoped BigOperators Topology
namespace JointCuts

/-- Factorial cancellation in the fixed-multiplier asymptotic argument. -/
theorem ratio_factorization (n r : ℕ) (hn : 0 < n) :
    rampProduct (n+r) (n+r)/twoRampProduct n r =
      (∏ t ∈ Finset.range r, ((n : ℝ)+1+t)/((n : ℝ)+r)) *
      ((n : ℝ)/((n : ℝ)+r))^n * (((r : ℝ)+1)^r/r.factorial) := by
  rw [multiplicative_product_ratio n r hn, Finset.prod_div_distrib]
  have hp : (∏ t ∈ Finset.range r, ((n : ℝ)+1+t)) = ((n+1).ascFactorial r : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    rfl
  rw [hp]
  simp only [Finset.prod_const, Finset.card_range, div_pow]
  have hf : (n.factorial : ℝ)*((n+1).ascFactorial r : ℝ) = ((n+r).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_ascFactorial n r
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hrf : (r.factorial : ℝ) ≠ 0 := by positivity
  have hnr : (n : ℝ)+r ≠ 0 := by positivity
  rw [← hf, pow_add]
  field_simp

/-- Proposition 5.1's scalar limit for the rearranged coefficient-product ratio. -/
theorem fixed_product_ratio_limit (r : ℕ) :
    Tendsto (fun n : ℕ => rampProduct (n+r) (n+r)/twoRampProduct n r)
      atTop (𝓝 ((((r : ℝ)+1)^r/r.factorial)*Real.exp (-(r : ℝ)))) := by
  have hterm (t : ℕ) :
      Tendsto (fun n : ℕ => ((n : ℝ)+1+t)/((n : ℝ)+r)) atTop (𝓝 1) := by
    have hbase := tendsto_natCast_div_add_atTop (r : ℝ)
    have hden : Tendsto (fun n : ℕ => (n : ℝ)+(r : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hsmall := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)+t) atTop (𝓝 (1+t))).div_atTop hden
    have hadd := hbase.add hsmall
    simpa [add_div, add_assoc] using hadd
  have hprod : Tendsto (fun n : ℕ => ∏ t ∈ Finset.range r, ((n : ℝ)+1+t)/((n : ℝ)+r)) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (Finset.range r) (fun t _ => hterm t)
  have h := (hprod.mul (shifted_power_limit (r : ℝ))).mul_const (((r : ℝ)+1)^r/r.factorial)
  have heq : (fun n : ℕ => rampProduct (n+r) (n+r)/twoRampProduct n r) =ᶠ[atTop]
      (fun n : ℕ => (∏ t ∈ Finset.range r, ((n : ℝ)+1+t)/((n : ℝ)+r))*
        ((n : ℝ)/((n : ℝ)+r))^n*(((r : ℝ)+1)^r/r.factorial)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact ratio_factorization n r hn
  apply (tendsto_congr' heq).mpr
  simpa [mul_comm] using h

#print axioms fixed_product_ratio_limit
end JointCuts
