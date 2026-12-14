import Separate
open Set
open scoped RealInnerProductSpace
namespace QFree
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable {C : Set (E × F)}
lemma annihilator (h : (interior C).Nonempty) (g : E) (b : F) (hb : ‖b‖ = 1)
    (e : ∀ w ∈ C, ⟪g,w.1⟫ = ⟪b,w.2⟫) : False := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
  have a : w + ((0:E), (r/2) • b) ∈ Metric.ball w r := by
    rw [Metric.mem_ball, dist_eq_norm,add_sub_cancel_left,Prod.norm_def]
    simp [norm_smul,hb,Real.norm_of_nonneg (show 0 ≤ r/2 by linarith),hr]

  have d := e _ (k a)
  simp only [Prod.fst_add, Prod.snd_add,add_zero,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hb] at d
  linarith [e w (interior_subset hw)]

section
variable [CompleteSpace E]
lemma unitNormal (c : Cone C) (s : Safe C) (h : (interior C).Nonempty)
    (b : F) (hb : ‖b‖ = 1) : ∃ g : E, ‖g‖ = 1 ∧ Valid C (g,b) := by
  obtain ⟨g,hg,v⟩ := separate c s b hb
  obtain ⟨j,_,u⟩ := separate c s (-b) (by rw [norm_neg,hb])
  have nz : g+j ≠ 0 := by
    intro a
    apply annihilator h g b hb
    intro w hw
    have x := v w hw
    have y := u w hw
    have z := congrArg (fun p : E => ⟪p,w.1⟫) a
    simp only [B,inner_neg_left,inner_add_left,inner_zero_left] at x y z
    linarith
  have hn := norm_pos_iff.mpr nz
  let R := 2 / ‖g+j‖
  have hr : 0 ≤ R := by unfold R; positivity
  let f := fun t : ℝ => ‖g + t • (g+j)‖
  have l : 1 ≤ f R := by
    have a := norm_sub_norm_le (R • (g+j)) (-g)
    rw [norm_smul, Real.norm_of_nonneg hr, norm_neg,sub_neg_eq_add,add_comm (R • (g+j)) g,
      show R * ‖g+j‖ = 2 from div_mul_cancel₀ _ hn.ne'] at a
    unfold f
    linarith
  have r : f 0 ≤ 1 := by simpa [f] using hg
  have cf : Continuous f := (continuous_const.add (continuous_id.smul continuous_const)).norm
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hr cf.continuousOn (show (1:ℝ) ∈ Icc (f 0) (f R) from ⟨r,l⟩)
  refine ⟨g+t • (g+j),eq,?_⟩
  intro w hw
  have x := v w hw
  have y := u w hw
  simp only [B,inner_neg_left,inner_add_left,real_inner_smul_left] at x y ⊢
  linarith [mul_nonneg ht.1 (add_nonneg x y)]

end

def Region (G : F → E) : Set (E × F) := {w | ∀ b : F, ‖b‖ = 1 → 0 ≤ B (G b,b) w}
def UnitMap (G : F → E) := ∀ b : F, ‖b‖ = 1 → ‖G b‖ = 1
def Short (G : F → E) := ∀ a b : F, ‖a‖ = 1 → ‖b‖ = 1 → ⟪a,b⟫ ≤ ⟪G a,G b⟫

lemma regionSafe {G : F → E} (u : UnitMap G) : Safe (Region G) := by
  rintro ⟨x,y⟩ h
  simp only [q,B,real_inner_self_eq_norm_sq]
  by_cases hy : y = 0
  · simp [hy]

  have p := norm_pos_iff.mpr hy
  let b := ‖y‖⁻¹ • y
  have hb : ‖b‖ = 1 := by
    unfold b
    rw [norm_smul, Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']
  have eq : ⟪b,y⟫ = ‖y‖ := by
    unfold b
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc, inv_mul_cancel₀ p.ne',one_mul]
  have k := h b hb
  change 0 ≤ ⟪G b,x⟫ - ⟪b,y⟫ at k
  rw [eq] at k
  have d := (le_abs_self _).trans (abs_real_inner_le_norm (G b) x)
  rw [u b hb,one_mul] at d
  nlinarith

lemma regionCone (G : F → E) : Cone (Region G) := by
  constructor
  · intro b _
    simp [B]
  · intro x y hx hy b hb
    have a := hx b hb
    have d := hy b hb
    simp only [B, Prod.fst_add, Prod.snd_add, inner_add_right] at *
    linarith
  · intro x t ht hx b hb
    have a := mul_nonneg ht (hx b hb)
    simp only [B, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right] at *
    linarith

lemma nullGraph {G : F → E} (u : UnitMap G) {b : F} (h : ‖b‖ = 1) : q (G b,b) = 0 := by
  simp only [q,B,real_inner_self_eq_norm_sq,u b h,h,sub_self]

variable [CompleteSpace E]
theorem classification (full : (interior C).Nonempty) :
    MaxSafe C ↔ ∃ G : F → E, UnitMap G ∧ Short G ∧ C = Region G := by
  constructor
  · intro m
    have pick (b : F) : ∃ g : E, ‖b‖ = 1 → ‖g‖ = 1 ∧ Valid C (g,b) := by
      by_cases hb : ‖b‖ = 1
      · obtain ⟨g,h⟩ := unitNormal m.1 m.2.1 full b hb
        exact ⟨g,fun _ => h⟩
      exact ⟨0,fun h => False.elim (hb h)⟩
    choose G k using pick
    have u : UnitMap G := fun b hb => (k b hb).1
    have sub : C ⊆ Region G := fun w hw b hb => (k b hb).2 w hw
    refine ⟨G,u,?_,Subset.antisymm sub (m.2.2 _ (regionCone G) (regionSafe u) sub)⟩
    intro a b ha hb
    exact sub_nonneg.mp ((k a ha).2 _ (extendNull m (nullGraph u hb) (k b hb).2))
  · rintro ⟨G,u,d,rfl⟩
    apply ofHull (regionCone G) (regionSafe u)
    exact fun w hw b hb => hw (G b,b) (fun a ha => sub_nonneg.mpr (d a b ha hb)) (nullGraph u hb)

theorem fixedPoint (full : (interior C).Nonempty) (c : Cone C) (s : Safe C) :
    MaxSafe C ↔ C = Hull C := by
  refine ⟨fun m => Subset.antisymm (fun w hw z hz e => contact c s hz e w hw) ?_,
    fun e => ofHull c s e.ge⟩
  obtain ⟨G,u,d,eq⟩ := (classification full).mp m
  rw [eq]
  exact fun w hw b hb => hw (G b,b) (fun a ha => sub_nonneg.mpr (d a b ha hb)) (nullGraph u hb)

#print axioms classification
#print axioms fixedPoint
end QFree
