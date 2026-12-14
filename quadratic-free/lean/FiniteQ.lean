import Bridge
open Set
open scoped RealInnerProductSpace
namespace QFree
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable {I : Type} [Fintype I] (g : I → E) (b : I → F)

def Rows := {w : E × F | ∀ i, 0 ≤ B (g i,b i) w}
def Covers := ∀ y : F, ‖y‖ = 1 → ∃ t : I → ℝ, (∀ i, 0 ≤ t i) ∧
  (∑ i, t i • b i) = y ∧
  ∀ i j, t i ≠ 0 → t j ≠ 0 → ⟪g i,g j⟫ = ⟪b i,b j⟫

lemma cliqueNorm (t : I → ℝ)
    (eq : ∀ i j, t i ≠ 0 → t j ≠ 0 → ⟪g i,g j⟫ = ⟪b i,b j⟫) :
    ‖∑ i, t i • g i‖ = ‖∑ i, t i • b i‖ := by
  have h : ⟪∑ i, t i • g i,∑ i, t i • g i⟫ = ⟪∑ i, t i • b i,∑ i, t i • b i⟫ := by
    rw [sum_inner,sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum,inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right]
    by_cases a : t i = 0
    · simp [a]
    by_cases c : t j = 0
    · simp [c]
    rw [eq i j a c]
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

omit [Fintype I] in lemma rowsCone : Cone (Rows g b) := by
  constructor
  · intro i
    simp [B]
  · intro x y hx hy i
    have h := hx i
    have k := hy i
    simp only [B, Prod.fst_add, Prod.snd_add, inner_add_right] at *
    linarith
  · intro x t ht hx i
    have h := mul_nonneg ht (hx i)
    simp only [B, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right] at *
    linarith

lemma finiteSafe (cover : Covers g b) : Safe (Rows g b) := by
  have pick (y : F) : ∃ x : E, ‖y‖ = 1 → ‖x‖ = 1 ∧ Valid (Rows g b) (x,y) := by
    by_cases a : ‖y‖ = 1
    · obtain ⟨t,h,e,k⟩ := cover y a
      refine ⟨∑ i, t i • g i,fun _ => ⟨by rw [cliqueNorm g b t k,e,a],?_⟩⟩
      intro w hw
      change 0 ≤ ⟪∑ i, t i • g i,w.1⟫ - ⟪y,w.2⟫
      rw [← e,sum_inner,sum_inner,← Finset.sum_sub_distrib]
      apply Finset.sum_nonneg
      intro i _
      rw [real_inner_smul_left,real_inner_smul_left,← mul_sub]
      exact mul_nonneg (h i) (hw i)
    exact ⟨0,fun d => False.elim (a d)⟩
  choose G h using pick
  exact fun w hw => regionSafe (G := G) (fun y hy => (h y hy).1) w (fun y hy => (h y hy).2 w hw)

theorem finiteTest [Nontrivial F] (ug : ∀ i, ‖g i‖ = 1) (ub : ∀ i, ‖b i‖ = 1)
    (full : (interior (Rows g b)).Nonempty) (cover : Covers g b) :
    MaxFree (Rows g b) ↔ ∀ i j, ⟪b i,b j⟫ ≤ ⟪g i,g j⟫ := by
  rw [bridge full]
  have n (i : I) : q (g i,b i) = 0 := by
    simp only [q,B,real_inner_self_eq_norm_sq,ug,ub,sub_self]
  constructor
  · intro m i j
    have a : (g j,b j) ∈ Rows g b := extendNull m (n j) (fun _ hw => hw j)
    exact sub_nonneg.mp (a i)
  · intro h
    apply ofHull (rowsCone g b) (finiteSafe g b cover)
    exact fun w hw i => hw (g i,b i) (fun j => sub_nonneg.mpr (h j i)) (n i)

theorem simultaneousScalar (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ a + 2*t*b + t^2*c) ↔ -Real.sqrt (a*c) ≤ b := by
  have p := Real.sqrt_nonneg (a*c)
  have e := Real.sq_sqrt (mul_nonneg ha hc)
  constructor
  · intro h
    by_contra! d
    have nb : b < 0 := by linarith
    rcases hc.eq_or_lt with r|r
    · subst c
      have u := h ((a+1)/(-b)) (div_nonneg (by linarith) (by linarith))
      have eq : (a+1)/(-b)*(-b) = a+1 := div_mul_cancel₀ _ (by linarith)
      linarith
    · have u := h (-b/c) (div_nonneg (by linarith) hc)
      field_simp at u
      nlinarith [sq_nonneg (b+Real.sqrt (a*c)),mul_pos_of_neg_of_neg (show b + Real.sqrt (a*c) < 0 by linarith) (show b - Real.sqrt (a*c) < 0 by linarith)]
  · intro d t ht
    rcases hc.eq_or_lt with r|r
    · subst c
      simp at d
      nlinarith
    apply nonneg_of_mul_nonneg_left _ r
    nlinarith [sq_nonneg (t*c-Real.sqrt (a*c)),mul_nonneg (mul_nonneg ht hc) (show 0 ≤ b+Real.sqrt (a*c) by linarith)]

#print axioms finiteTest
#print axioms simultaneousScalar
end QFree
