import MainQ
open Set
open scoped RealInnerProductSpace
namespace QFree
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable {C : Set (E × F)}

def Free (C : Set (E × F)) := ∀ w ∈ interior C, 0 < q w
def MaxFree (C : Set (E × F)) :=
  Convex ℝ C ∧ Free C ∧ ∀ D, Convex ℝ D → Free D → C ⊆ D → D ⊆ C

lemma safeFree [Nontrivial F] (s : Safe C) : Free C := by
  rintro ⟨x,y⟩ h
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨v,hv⟩ := exists_ne (0:F)
  let a := (r / 2 / ‖v‖) • v
  have ha : ‖a‖ = r/2 := by
    have p := norm_pos_iff.mpr hv
    unfold a
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ p.ne']
  have aux (b : F) (hb : ‖b‖ = r/2) : 0 ≤ q (x,y+b) := by
    apply s
    apply k
    rw [Metric.mem_ball,dist_eq_norm,Prod.norm_def]
    simp [hb,hr]
  have l := aux a ha
  have d := aux (-a) (by rw [norm_neg,ha])
  simp only [q,B,real_inner_self_eq_norm_sq,norm_add_sq_real,inner_neg_right,norm_neg,ha] at l d ⊢
  nlinarith

lemma freeSafe (c : Convex ℝ C) (full : (interior C).Nonempty) (f : Free C) : Safe C := by
  have co : Continuous (q : E × F → ℝ) :=
    (continuous_fst.inner continuous_fst).sub (continuous_snd.inner continuous_snd)
  have sub : interior C ⊆ {z | 0 ≤ q z} := fun z hz => (f z hz).le
  have k := closure_minimal sub (isClosed_le continuous_const co)
  rw [c.closure_interior_eq_closure_of_nonempty_interior full] at k
  exact fun _ h => k (subset_closure h)

lemma radial (c : Convex ℝ C) (h : C.Nonempty) (s : Safe C) :
    ∃ D, Cone D ∧ Safe D ∧ C ⊆ D := by
  let D := {w | ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ C, w = t • x}
  obtain ⟨p,hp⟩ := h
  have zero : (0:E × F) ∈ D := ⟨0,le_rfl,p,hp,by simp⟩
  refine ⟨D,⟨zero,?_,?_⟩,?_,fun x hx => ⟨1,zero_le_one,x,hx,by simp⟩⟩
  · rintro _ _ ⟨a,ha,x,hx,rfl⟩ ⟨b,hb,y,hy,rfl⟩
    rcases (add_nonneg ha hb).eq_or_lt with e|e
    · rw [show a = 0 by linarith,show b = 0 by linarith,zero_smul,zero_smul,add_zero]
      exact zero
    have u := c hx hy (div_nonneg ha e.le) (div_nonneg hb e.le)
      (by rw [← add_div,div_self e.ne'])
    refine ⟨_,e.le,_,u,?_⟩
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ e.ne',mul_div_cancel₀ _ e.ne']
  · rintro _ t ht ⟨a,ha,x,hx,rfl⟩
    exact ⟨t*a,mul_nonneg ht ha,x,hx,(mul_smul t a x).symm⟩
  · rintro _ ⟨t,_,x,hx,rfl⟩
    have a := mul_nonneg (sq_nonneg t) (s x hx)
    simp only [q,B,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_right] at a ⊢
    linarith

lemma coneConvex (d : Cone C) : Convex ℝ C :=
  fun _ hx _ hy a b ha hb _ => d.add (d.scale a ha hx) (d.scale b hb hy)

theorem bridge [Nontrivial F] (h : (interior C).Nonempty) : MaxFree C ↔ MaxSafe C := by
  constructor
  · rintro ⟨c,f,m⟩
    have s := freeSafe c h f
    obtain ⟨D,d,r,sub⟩ := radial c (h.mono interior_subset) s
    have eq := Subset.antisymm sub (m D (coneConvex d) (safeFree r) sub)
    exact ⟨eq.symm ▸ d,s,fun A a v => m A (coneConvex a) (safeFree v)⟩
  · rintro ⟨c,s,m⟩
    refine ⟨coneConvex c,safeFree s,?_⟩
    intro A a f sub
    have t := h.mono (interior_mono sub)
    obtain ⟨D,d,r,u⟩ := radial a (t.mono interior_subset) (freeSafe a t f)
    exact u.trans (m D d r (sub.trans u))

theorem homogeneous [Nontrivial F] [CompleteSpace E] (h : (interior C).Nonempty) :
    MaxFree C ↔ ∃ G : F → E, UnitMap G ∧
      (∀ a b : F, ‖a‖ = 1 → ‖b‖ = 1 → ‖G a - G b‖ ≤ ‖a-b‖) ∧ C = Region G := by
  rw [bridge h,classification h]
  apply exists_congr
  intro G
  refine and_congr_right fun u => and_congr ?_ Iff.rfl
  unfold Short
  refine ⟨fun d a b ha hb => ?_,fun d a b ha hb => ?_⟩
  · have e := d a b ha hb
    have l := norm_sub_sq_real (G a) (G b)
    rw [u a ha,u b hb] at l
    nlinarith [norm_sub_sq_real a b,norm_nonneg (a-b)]
  · have e := pow_le_pow_left₀ (norm_nonneg _) (d a b ha hb) 2
    rw [norm_sub_sq_real,norm_sub_sq_real,u a ha,u b hb,ha,hb] at e
    linarith

#print axioms homogeneous
end QFree
