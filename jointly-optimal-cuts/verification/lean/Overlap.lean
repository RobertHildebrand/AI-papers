import Mathlib
open scoped BigOperators
namespace JointCuts

def cutRegion {ι : Type*} [Fintype ι] (a : ι → ℝ) : Set (ι → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ ∑ i, a i * z i ≤ 1}

theorem intersection_subset_average {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    cutRegion a ∩ cutRegion b ⊆ cutRegion (fun i => (a i+b i)/2) := by
  intro z hz
  refine ⟨hz.1.1, ?_⟩
  have heq : (∑ i, (a i+b i)/2*z i) =
      ((∑ i, a i*z i)+(∑ i, b i*z i))/2 := by
    simp_rw [add_div, add_mul, Finset.sum_add_distrib]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [heq]
  linarith [hz.1.2, hz.2.2]

theorem intersection_measure_le_average {ι : Type*} [Fintype ι]
    [MeasurableSpace (ι → ℝ)] (μ : MeasureTheory.Measure (ι → ℝ)) (a b : ι → ℝ) :
    μ (cutRegion a ∩ cutRegion b) ≤ μ (cutRegion (fun i => (a i+b i)/2)) :=
  MeasureTheory.measure_mono (intersection_subset_average a b)

theorem overlap_factor_le_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*Real.sqrt (a*b)/(a+b) ≤ 1 := by
  apply (div_le_one (by positivity : 0 < a+b)).2
  have hroot := Real.sq_sqrt (le_of_lt (mul_pos ha hb))
  have hnon := Real.sqrt_nonneg (a*b)
  nlinarith [sq_nonneg (a-b)]

theorem overlap_ratio_sq_antitone (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    4*y/(1+y)^2 ≤ 4*x/(1+x)^2 := by
  have hx0 : 0 < 1+x := by linarith
  have hy0 : 0 < 1+y := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hprod : 0 ≤ (y-x)*(x*y-1) := by
    apply mul_nonneg (sub_nonneg.mpr hxy)
    nlinarith
  nlinarith

/-- Monotonicity of the actual square-root factor on ratios at least one. -/
theorem overlap_ratio_antitone (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    2*Real.sqrt y/(1+y) ≤ 2*Real.sqrt x/(1+x) := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  simpa [div_pow, mul_pow, Real.sq_sqrt hx0, Real.sq_sqrt hy0, show (2 : ℝ)^2 = 4 by norm_num] using
    overlap_ratio_sq_antitone x y hx hxy

theorem eta_lt_one (j k : ℝ) (hj : 0 < j) (hjk : j < k) :
    2*Real.sqrt (j*k)/(j+k) < 1 := by
  apply (div_lt_one (by linarith)).2
  have hr := Real.sq_sqrt (le_of_lt (mul_pos hj (lt_trans hj hjk)))
  have hn := Real.sqrt_nonneg (j*k)
  have hd := sq_pos_of_pos (sub_pos.mpr hjk)
  nlinarith

theorem product_overlap_bound {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (ht : t ⊆ s) (f : ι → ℝ) (η : ℝ)
    (hn : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1)
    (hgood : ∀ i ∈ t, f i ≤ η) :
    ∏ i ∈ s, f i ≤ η^t.card := by
  have hdisj : Disjoint t (s \ t) := by
    apply Finset.disjoint_left.mpr
    intro i hi hit
    exact (Finset.mem_sdiff.mp hit).2 hi
  have heq : s = t ∪ (s \ t) := (Finset.union_sdiff_of_subset ht).symm
  have hsmall : ∏ i ∈ t, f i ≤ η^t.card := by
    simpa using Finset.prod_le_prod (fun i hi => hn i (ht hi)) hgood
  have hrest : ∏ i ∈ s \ t, f i ≤ 1 := by
    apply Finset.prod_le_one
    · intro i hi; exact hn i (Finset.mem_sdiff.mp hi).1
    · intro i hi; exact h1 i (Finset.mem_sdiff.mp hi).1
  have hleft : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg (fun i hi => hn i (ht hi))
  calc
    ∏ i ∈ s, f i = (∏ i ∈ t, f i)*(∏ i ∈ s \ t, f i) := by
      conv_lhs => rw [heq, Finset.prod_union hdisj]
    _ ≤ (∏ i ∈ t, f i)*1 := mul_le_mul_of_nonneg_left hrest hleft
    _ ≤ η^t.card := by simpa using hsmall

#print axioms intersection_measure_le_average
#print axioms overlap_factor_le_one
#print axioms overlap_ratio_sq_antitone
#print axioms product_overlap_bound
end JointCuts
