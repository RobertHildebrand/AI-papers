import FiniteQ
open Set
open scoped RealInnerProductSpace
namespace QFree
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable {D : Set (E × F)} {p : E × F}

lemma strictSlack (c : Cone D) (s : Safe D) (hp : p ∈ D) (avoid : -p ∉ D)
    (strict : ∀ z ∈ D, z ≠ 0 → q z = 0 → 0 < B z p)
    (x : E × F) (hx : x ∈ D) (nx : x ≠ 0) :
    -Real.sqrt (q x * q p) < B p x := by
  have qp : 0 < q p := by
    rcases (s p hp).eq_or_lt with e|e
    · have np : p ≠ 0 := by intro h; apply avoid; rw [h,neg_zero]; exact c.zero
      exact False.elim ((strict p hp np e.symm).ne e)
    exact e
  have k := (simultaneousScalar (q x) (B p x) (q p) (s x hx) qp.le).mp
    (fun t ht => by rw [← expand]; exact s _ (c.add hx (c.scale t ht hp)))
  refine lt_of_le_of_ne k ?_
  intro eq
  by_cases h : q x = 0
  · have l := strict x hx nx h
    rw [h,zero_mul,Real.sqrt_zero,neg_zero] at eq
    unfold B at eq
    rw [real_inner_comm x.1 p.1,real_inner_comm x.2 p.2] at eq
    exact l.ne eq
  have qx := lt_of_le_of_ne (s x hx) (Ne.symm h)
  have nb : B p x < 0 := eq ▸ neg_neg_of_pos (Real.sqrt_pos.mpr (mul_pos qx qp))
  let t := -B p x / q p
  have ht : 0 < t := div_pos (neg_pos.mpr nb) qp
  have e : t*q p = -B p x := div_mul_cancel₀ _ qp.ne'
  have r : B p x ^ 2 = q x * q p := by rw [← eq,neg_sq,Real.sq_sqrt (mul_nonneg qx.le qp.le)]
  have null : q (x+t • p) = 0 := by
    rw [expand]
    apply (mul_eq_zero.mp (show (q x + 2*t*B p x + t^2*q p)*q p = 0 by
      nlinarith [congrArg (fun a : ℝ => a^2) e,congrArg (fun a => a * B p x) e])).resolve_right qp.ne'
  have nz : x+t • p ≠ 0 := by
    intro a
    apply avoid
    have h := c.scale t⁻¹ (by positivity) hx
    rw [eq_neg_of_add_eq_zero_left a,smul_neg,inv_smul_smul₀ ht.ne'] at h
    exact h
  have l := strict _ (c.add hx (c.scale t ht.le hp)) nz null
  simp only [q,B,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,inner_add_left,
    real_inner_smul_left] at l e
  rw [real_inner_comm p.1 x.1,real_inner_comm p.2 x.2] at l
  linarith

theorem localExtension [ProperSpace (E × F)] (c : Cone D) (s : Safe D) (closed : IsClosed D)
    (hp : p ∈ D) (avoid : -p ∉ D) (strict : ∀ z ∈ D, z ≠ 0 → q z = 0 → 0 < B z p) :
    ∃ U : Set (E × F), IsOpen U ∧ p ∈ U ∧
      ∀ w ∈ U, ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → 0 ≤ q (x + t • w) := by
  have np : p ≠ 0 := by intro h; apply avoid; rw [h,neg_zero]; exact c.zero
  have qp : 0 < q p := (s p hp).lt_of_ne (fun h => (strict p hp np h.symm).ne h)
  let K := Metric.sphere (0:E × F) 1 ∩ D
  let A := {a : (E × F) × (E × F) | -Real.sqrt (q a.2 * q a.1) < B a.1 a.2}
  have co : Continuous (q : E × F → ℝ) :=
    (continuous_fst.inner continuous_fst).sub (continuous_snd.inner continuous_snd)
  have op : IsOpen A := isOpen_lt (((co.comp continuous_snd).mul (co.comp continuous_fst)).sqrt.neg)
    ((continuous_fst.fst.inner continuous_snd.fst).sub (continuous_fst.snd.inner continuous_snd.snd))
  have sub : ({p} : Set (E × F)) ×ˢ K ⊆ A := by
    rintro ⟨w,x⟩ ⟨rfl,hx,hd⟩
    exact strictSlack c s hp avoid strict x hd (by intro e; simp [e] at hx)
  obtain ⟨U,V,o,_,u,v,k⟩ := generalized_tube_lemma isCompact_singleton
    ((isCompact_sphere (0:E × F) 1).inter_right closed) op sub
  refine ⟨U ∩ {w | 0 < q w},o.inter (isOpen_lt continuous_const co),⟨u rfl,qp⟩,?_⟩
  rintro w ⟨hw,hq⟩ x hx t ht
  change 0 < q w at hq
  by_cases h : x = 0
  · rw [expand,h]
    simp only [show q (0 : E × F) = 0 by simp [q,B],show B w (0 : E × F) = 0 by simp [B]]
    nlinarith [mul_nonneg (sq_nonneg t) hq.le]
  have nx := norm_pos_iff.mpr h
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ D := c.scale _ (by positivity) hx
  have yy : y ∈ K := ⟨by
    rw [Metric.mem_sphere,dist_zero_right]
    unfold y
    rw [norm_smul, Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ nx.ne'],hy⟩
  have a : -Real.sqrt (q y * q w) < B w y := k (show (w,y) ∈ U ×ˢ V from ⟨hw,v yy⟩)
  have b := (simultaneousScalar _ _ _ (s y hy) hq.le).mpr a.le (t/‖x‖) (by positivity)
  rw [← expand] at b
  have e : x + t • w = ‖x‖ • (y + (t/‖x‖) • w) := by
    unfold y
    rw [smul_add,smul_inv_smul₀ nx.ne',smul_smul,mul_div_cancel₀ _ nx.ne']
  rw [e]
  have d := mul_nonneg (sq_nonneg ‖x‖) b
  simp only [q,B,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_right] at d ⊢
  linarith

#print axioms localExtension
end QFree
