import Mathlib
open scoped BigOperators
noncomputable section
namespace JointCuts

/-- Product of the ramp coefficients 1/D,...,n/D. -/
def rampProduct (n : ℕ) (D : ℝ) : ℝ := ∏ i ∈ Finset.range n, ((i+1 : ℕ) : ℝ)/D

theorem ramp_product_formula (n : ℕ) (D : ℝ) :
    rampProduct n D = (n.factorial : ℝ)/D^n := by
  unfold rampProduct
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_range]
  congr 1
  exact_mod_cast Finset.prod_range_add_one_eq_factorial n

/-- Product of the two coefficient ramps in Proposition 5.1, before permutation. -/
def twoRampProduct (n r : ℕ) : ℝ := rampProduct n n * rampProduct r (r+1)

theorem two_ramp_product_formula (n r : ℕ) :
    twoRampProduct n r = ((n.factorial : ℝ)*r.factorial)/
      ((n : ℝ)^n*((r : ℝ)+1)^r) := by
  simp only [twoRampProduct, ramp_product_formula]
  ring

/-- Exact coefficient-product ratio; n=q-k and r=k-1. -/
theorem multiplicative_product_ratio (n r : ℕ) (hn : 0 < n) :
    rampProduct (n+r) (n+r) / twoRampProduct n r =
      ((n+r).factorial : ℝ)/((n : ℝ)+r)^(n+r) *
      ((n : ℝ)^n/n.factorial) * (((r : ℝ)+1)^r/r.factorial) := by
  simp only [ramp_product_formula, two_ramp_product_formula, Nat.cast_add]
  field_simp

/-- The k=2 coefficient-product ratio in Proposition 4.1. -/
theorem second_cut_product_ratio (n : ℕ) (hn : 0 < n) :
    rampProduct (n+1) (n+1) / twoRampProduct n 1 =
      2*((n : ℝ)/((n : ℝ)+1))^n := by
  have h := multiplicative_product_ratio n 1 hn
  norm_num only [Nat.cast_one] at h
  rw [h]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.factorial_one, pow_one, div_one]
  rw [pow_succ, div_pow]
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp
  <;> ring

#print axioms ramp_product_formula
#print axioms multiplicative_product_ratio
#print axioms second_cut_product_ratio
end JointCuts
