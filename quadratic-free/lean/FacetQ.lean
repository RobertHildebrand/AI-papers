import FiniteQ

open scoped RealInnerProductSpace
namespace QFree
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {I : Type} [Fintype I] (g : I → E) (b : I → F)

/-- A nonnegative source representation supported on an equality clique
lifts to the target. All vectors here are normalized. -/
theorem liftClique (u : ∀ i, ‖g i‖ = 1) (v : ∀ i, ‖b i‖ = 1)
    (d : ∀ i j, ⟪b i,b j⟫ ≤ ⟪g i,g j⟫) (i : I) (t : I → ℝ)
    (p : ∀ j, 0 ≤ t j) (h : (∑ j, t j • b j) = b i)
    (k : ∀ j l, t j ≠ 0 → t l ≠ 0 → ⟪g j,g l⟫ = ⟪b j,b l⟫) :
    (∑ j, t j • g j) = g i := by
  have n := cliqueNorm g b t k
  rw [h,v] at n
  have ge : ⟪∑ j, t j • b j,b i⟫ ≤ ⟪∑ j, t j • g j,g i⟫ := by
    rw [sum_inner,sum_inner]
    apply Finset.sum_le_sum
    intro j _
    rw [real_inner_smul_left,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (d j i) (p j)
  rw [h,real_inner_self_eq_norm_sq,v] at ge
  have l := norm_sub_sq_real (∑ j, t j • g j) (g i)
  rw [n,u] at l
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith

/-- Any nonnegative representation that lifts must have clique support. -/
theorem supportClique (d : ∀ i j, ⟪b i,b j⟫ ≤ ⟪g i,g j⟫) (t : I → ℝ)
    (p : ∀ j, 0 ≤ t j) (h : ‖∑ j, t j • g j‖ = ‖∑ j, t j • b j‖) :
    ∀ i j, t i ≠ 0 → t j ≠ 0 → ⟪g i,g j⟫ = ⟪b i,b j⟫ := by
  let a := fun i j => t i * (t j * ⟪g i,g j⟫) - t i * (t j * ⟪b i,b j⟫)
  have pos (i j : I) : 0 ≤ a i j := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (d i j) (p j)) (p i))
  have z : (∑ i, ∑ j, a i j) = 0 := by
    have l := congrArg (fun x : ℝ => x^2) h
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq] at l
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right] at l
    simp only [a,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    simpa only [real_inner_comm] using l
  intro i j hi hj
  have zi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg (fun l _ => pos k l))).mp z i (Finset.mem_univ i)
  have zij := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => pos i l)).mp zi j (Finset.mem_univ j)
  exact mul_left_cancel₀ hj (mul_left_cancel₀ hi (sub_eq_zero.mp zij))

/-- Three evaluations of the diagonal Lyapunov quadratic form. -/
def cycleForm (a b c x y z : ℝ) := a*x*(x+2*z)+b*y*(y-2*x)+c*z*(z-2*y)

theorem cycleObstruction (a b c : ℝ) :
    ¬ (∀ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < cycleForm a b c x y z) := by
  intro h
  have l := h 1 1 0 (by simp)
  have r := h 0 1 1 (by simp)
  have s := h 1 0 (-1) (by simp)
  unfold cycleForm at l r s
  linarith

/-- Two clique representations of the same source have compatible supports.
The norm equality hypotheses follow from cliqueNorm. -/
theorem compatible (d : ∀ i j, ⟪b i,b j⟫ ≤ ⟪g i,g j⟫) (t s : I → ℝ)
    (p : ∀ j, 0 ≤ t j) (r : ∀ j, 0 ≤ s j)
    (h : (∑ j, t j • b j) = ∑ j, s j • b j)
    (kt : ‖∑ j, t j • g j‖ = ‖∑ j, t j • b j‖)
    (ks : ‖∑ j, s j • g j‖ = ‖∑ j, s j • b j‖) :
    ∀ i j, t i ≠ 0 → s j ≠ 0 → ⟪g i,g j⟫ = ⟪b i,b j⟫ := by
  let a := fun i j => t i * (s j * ⟪g i,g j⟫) - t i * (s j * ⟪b i,b j⟫)
  have pos (i j : I) : 0 ≤ a i j := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (d i j) (r j)) (p i))
  have z : (∑ i, ∑ j, a i j) ≤ 0 := by
    have l := real_inner_le_norm (∑ j, t j • g j) (∑ j, s j • g j)
    rw [kt,ks,h,← sq,← real_inner_self_eq_norm_sq] at l
    have c : ⟪∑ j, t j • g j,∑ j, s j • g j⟫ ≤
        ⟪∑ j, t j • b j,∑ j, s j • b j⟫ := by rw [h]; exact l
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right] at c
    simp only [a,Finset.sum_sub_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => s i * (t j * ⟪b j,b i⟫))] at c
    apply sub_nonpos.mpr
    simpa only [mul_left_comm] using c
  intro i j hi hj
  have ze := le_antisymm z (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun m _ => pos k m)))
  have zi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg (fun m _ => pos k m))).mp ze i (Finset.mem_univ i)
  have zij := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => pos i m)).mp zi j (Finset.mem_univ j)
  exact mul_left_cancel₀ hj (mul_left_cancel₀ hi (sub_eq_zero.mp zij))

/-- A nearest point cannot have a residual with positive inner product
with an admissible unit direction. -/
theorem improveResidual (v u : F) (hu : ‖u‖ = 1) (h : 0 < ⟪v,u⟫) :
    ∃ t : ℝ, 0 < t ∧ ‖v - t • u‖ ^ 2 < ‖v‖ ^ 2 := by
  refine ⟨⟪v,u⟫, h, ?_⟩
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hu,Real.norm_eq_abs,abs_of_pos h]
  nlinarith
end QFree
