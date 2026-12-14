import CoreQ
open Set
open scoped RealInnerProductSpace
namespace QFree
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable {C : Set (E × F)} [CompleteSpace E]

lemma separate (c : Cone C) (s : Safe C) (b : F) (hb : ‖b‖ = 1) :
    ∃ g : E, ‖g‖ ≤ 1 ∧ Valid C (g,b) := by
  let U := {p : E × F | ‖p.1‖ < ⟪b,p.2⟫}
  have bb : ⟪b,b⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hb,one_pow]
  have cv : Convex ℝ U := by
    intro x hx y hy a d ha hd e
    change ‖x.1‖ < ⟪b,x.2⟫ at hx
    change ‖y.1‖ < ⟪b,y.2⟫ at hy
    change ‖a • x.1 + d • y.1‖ < ⟪b,a • x.2 + d • y.2⟫
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hd,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases ha.eq_or_lt with h|h
    · subst a
      simp at e
      simpa [e] using hy
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h) (mul_le_mul_of_nonneg_left hy.le hd)
  have op : IsOpen U := isOpen_lt continuous_fst.norm (continuous_const.inner continuous_snd)
  have cc : Convex ℝ C := fun _ hx _ hy a d ha hd _ => c.add (c.scale a ha hx) (c.scale d hd hy)
  have dis : Disjoint U C := by
    apply disjoint_left.mpr
    intro p hp h
    have l : ‖p.1‖ < ‖p.2‖ := by
      have t := (le_abs_self _).trans (abs_real_inner_le_norm b p.2)
      rw [hb,one_mul] at t
      exact lt_of_lt_of_le hp t
    have a := s p h
    simp only [q,B,real_inner_self_eq_norm_sq] at a
    nlinarith [norm_nonneg p.1]
  obtain ⟨f,u,neg,pos⟩ := geometric_hahn_banach_open cv op cc dis
  have u0 := pos 0 c.zero
  rw [map_zero] at u0
  have fb := neg (0,b) (by change ‖(0 : E)‖ < ⟪b,b⟫; simp [hb])
  have fn : f (0,b) < 0 := fb.trans_le u0
  have uz : 0 ≤ u := by
    by_contra! h
    let t := u / f (0,b)
    have ht : 0 < t := div_pos_of_neg_of_neg h fn
    have a := neg (t • ((0:E),b)) (by
      change ‖t • (0:E)‖ < ⟪b,t • b⟫
      simpa [real_inner_smul_right,hb] using ht)
    rw [map_smul,smul_eq_mul,show t * f (0,b) = u from div_mul_cancel₀ _ fn.ne] at a
    exact lt_irrefl _ a
  have bound (x : E) (y : F) (h : ‖x‖ ≤ ⟪b,y⟫) : f (x,y) ≤ 0 := by
    by_contra! hf
    let t := -f (0,b) / f (x,y)
    have ht : 0 < t := div_pos (by linarith) hf
    have k := neg (((0:E),b) + t • (x,y)) (by
      change ‖(0:E) + t • x‖ < ⟪b,b + t • y⟫
      rw [zero_add,norm_smul,Real.norm_of_nonneg ht.le,inner_add_right,bb,real_inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left h ht.le])
    rw [map_add,map_smul,smul_eq_mul,show t * f (x,y) = -f (0,b) from div_mul_cancel₀ _ hf.ne'] at k
    linarith
  have fy (y : F) : f (0,y) = ⟪b,y⟫ * f (0,b) := by
    have a := bound 0 (y - ⟪b,y⟫ • b) (by simp [inner_sub_right,real_inner_smul_right,hb])
    have d := bound 0 (⟪b,y⟫ • b - y) (by simp [inner_sub_right,real_inner_smul_right,hb])
    rw [show ((0:E),y - ⟪b,y⟫ • b) = (0,y) - ⟪b,y⟫ • ((0:E),b) by simp, map_sub,map_smul,smul_eq_mul] at a
    rw [show ((0:E),⟪b,y⟫ • b - y) = ⟪b,y⟫ • ((0:E),b) - (0,y) by simp, map_sub,map_smul,smul_eq_mul] at d
    linarith
  obtain ⟨g,hg⟩ := (InnerProductSpace.toDual ℝ E).surjective
    ((-f (0,b))⁻¹ • f.comp (ContinuousLinearMap.inl ℝ E F))
  have eq (x : E) (y : F) : f (x,y) = -f (0,b) * (⟪g,x⟫ - ⟪b,y⟫) := by
    have l := DFunLike.congr_fun hg x
    change ⟪g,x⟫ = (-f (0,b))⁻¹ * f (x,0) at l
    have r : f (x,y) = f (x,0) + f (0,y) := by rw [← map_add]; simp
    rw [r,fy,l,mul_sub,← mul_assoc,mul_inv_cancel₀ (neg_ne_zero.mpr fn.ne)]
    ring
  refine ⟨g,?_,?_⟩
  · have a := bound g (‖g‖ • b) (by simp [real_inner_smul_right,hb])
    rw [eq,real_inner_self_eq_norm_sq,real_inner_smul_right,bb] at a
    by_contra! h
    exact (not_lt_of_ge a) (mul_pos (by linarith) (by nlinarith))
  · rintro ⟨x,y⟩ h
    have a := uz.trans (pos _ h)
    rw [eq] at a
    exact nonneg_of_mul_nonneg_right a (by linarith)
end QFree
