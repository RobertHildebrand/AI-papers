import Mathlib
open scoped BigOperators
namespace JointCuts

/-- Finitely many nonnegative slacks admit one strictly positive extrapolation scale. -/
theorem finite_slack_scale {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hz : ∀ i, a i=0 → b i=0) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ ∀ i, 0 ≤ a i-t*b i := by
  classical
  let T := ∑ i, b i/a i
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => div_nonneg (hb i) (ha i))
  refine ⟨1/(2+T), by positivity, (div_lt_one (by positivity)).2 (by linarith), ?_⟩
  intro i
  by_cases hi : a i=0
  · simp [hi, hz i hi]
  have hai : 0<a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
  have hterm : b i/a i ≤ T := Finset.single_le_sum
    (fun j _ => div_nonneg (hb j) (ha j)) (Finset.mem_univ i)
  have hmul : b i ≤ T*a i := (div_le_iff₀ hai).mp hterm
  have hbound : b i/(2+T) ≤ a i := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  rw [one_div_mul_eq_div]
  linarith

/-- Tight-inequality obstruction for a polyhedron in a real vector space. -/
theorem tight_inequality_obstruction {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] (l : ι → V →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (v p : V) (hv : v ∈ ({x | ∀ i, 0 ≤ l i x+c i} : Set V).extremePoints ℝ)
    (hp : ∀ i, 0 ≤ l i p+c i) (hne : p ≠ v) :
    ∃ i, l i v+c i=0 ∧ 0<l i p+c i := by
  classical
  by_contra h
  push Not at h
  have hv0 : ∀ i, 0 ≤ l i v+c i := hv.1
  have hz : ∀ i, l i v+c i=0 → l i p+c i=0 := by
    intro i hi
    exact le_antisymm (h i hi) (hp i)
  obtain ⟨t,ht,ht1,hs⟩ := finite_slack_scale (fun i => l i v+c i)
    (fun i => l i p+c i) hv0 hp hz
  let w : V := (1-t)⁻¹ • (v-t • p)
  have ht0 : 1-t ≠ 0 := by linarith
  have hw : ∀ i, 0 ≤ l i w+c i := by
    intro i
    have heq : l i w+c i = ((l i v+c i)-t*(l i p+c i))/(1-t) := by
      dsimp [w]
      simp only [map_smul, map_sub, smul_eq_mul]
      field_simp
      <;> ring
    rw [heq]
    exact div_nonneg (hs i) (by linarith)
  have hseg : v ∈ openSegment ℝ p w := by
    refine ⟨t,1-t,ht,by linarith,by ring,?_⟩
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
    abel
  exact hne ((mem_extremePoints.mp hv).2 p hp w hw hseg).1

#print axioms tight_inequality_obstruction
end JointCuts
