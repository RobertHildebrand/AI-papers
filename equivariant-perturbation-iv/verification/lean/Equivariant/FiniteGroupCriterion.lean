import Equivariant.FiniteInequalities

namespace Equivariant

variable {G : Type*} [AddCommGroup G]

def SubadditiveProfile (π : G → ℝ) : Prop := ∀ x y, π (x+y) ≤ π x+π y

def NormalizedProfile (f : G) (π : G → ℝ) : Prop :=
  π 0=0 ∧ π f=1 ∧ SubadditiveProfile π

def SymmetricProfile (f : G) (π : G → ℝ) : Prop := ∀ x, π x+π (f-x)=1

def MinimalProfile (f : G) (π : G → ℝ) : Prop := NormalizedProfile f π ∧ SymmetricProfile f π

lemma subadditive_nsmul_bound (π : G → ℝ) (h0 : π 0=0) (hπ : SubadditiveProfile π)
    (x : G) (n : ℕ) : π (n • x) ≤ (n:ℝ)*π x := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith [hπ (n • x) x]

/-- Finite order makes nonnegativity a consequence of subadditivity and
normalization; it need not be added as a separate matrix constraint. -/
theorem finite_subadditive_nonnegative [Finite G] (π : G → ℝ)
    (h0 : π 0=0) (hπ : SubadditiveProfile π) (x : G) : 0 ≤ π x := by
  have h := subadditive_nsmul_bound π h0 hπ x (addOrderOf x)
  rw [addOrderOf_nsmul_eq_zero,h0] at h
  have hn : (0:ℝ)<addOrderOf x := by exact_mod_cast (addOrderOf_pos x)
  nlinarith

noncomputable def normalizationMap (f : G) : (G → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.proj (0:G)).prod (LinearMap.proj f)

noncomputable def subadditivityRow (p : G × G) : (G → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (p.1+p.2) : (G → ℝ) →ₗ[ℝ] ℝ)-
    LinearMap.proj p.1-LinearMap.proj p.2

lemma normalizationMap_apply (f : G) (π : G → ℝ) : normalizationMap f π=(π 0,π f) := rfl
lemma subadditivityRow_apply (p : G × G) (π : G → ℝ) :
    subadditivityRow p π=π (p.1+p.2)-π p.1-π p.2 := rfl

lemma normalizedProfile_feasible (f : G) (π : G → ℝ) :
    NormalizedProfile f π ↔
      LinearFeasible (normalizationMap f) (0,1) subadditivityRow (fun _ => 0) π := by
  simp only [NormalizedProfile,SubadditiveProfile,LinearFeasible,normalizationMap_apply,
    subadditivityRow_apply,Prod.mk.injEq]
  constructor
  · rintro ⟨h0,hf,hsub⟩
    exact ⟨⟨h0,hf⟩,fun p => by linarith [hsub p.1 p.2]⟩
  · rintro ⟨⟨h0,hf⟩,hsub⟩
    exact ⟨h0,hf,fun x y => by have h := hsub (x,y); dsimp at h; linarith⟩

/-- The precise kernel criterion for normalized finite subadditive profiles. -/
theorem finite_profile_kernel_criterion [Fintype G] (f : G) (π : G → ℝ)
    (hπ : NormalizedProfile f π) :
    MidpointExtreme (NormalizedProfile f) π ↔
      ∀ w : G → ℝ, w 0=0 → w f=0 →
        (∀ x y, π x+π y=π (x+y) → w x+w y=w (x+y)) → w=0 := by
  have hpoly := finite_active_constraint_criterion (normalizationMap f) (0,1)
    subadditivityRow (fun _ => 0) π ((normalizedProfile_feasible f π).mp hπ)
  have hpred : NormalizedProfile f=LinearFeasible (normalizationMap f) (0,1)
      subadditivityRow (fun _ => 0) := by
    funext v
    exact propext (normalizedProfile_feasible f v)
  rw [hpred]
  rw [hpoly]
  simp only [normalizationMap_apply,subadditivityRow_apply,
    show (0 : ℝ × ℝ)=(0,0) from rfl,Prod.mk.injEq]
  constructor
  · intro h w h0 hf hadd
    apply h w ⟨h0,hf⟩
    intro p hp
    have he := hadd p.1 p.2 (by linarith)
    linarith
  · intro h w hw hadd
    apply h w hw.1 hw.2
    intro x y hxy
    have he := hadd (x,y) (by dsimp; linarith)
    linarith

/-- In a midpoint decomposition of a symmetric profile, the nonnegative
symmetry slacks of the normalized subadditive summands both vanish. -/
lemma midpoint_inherits_symmetry (f : G) (π a b : G → ℝ)
    (hπ : SymmetricProfile f π) (ha : NormalizedProfile f a) (hb : NormalizedProfile f b)
    (hmid : a+b=π+π) : SymmetricProfile f a ∧ SymmetricProfile f b := by
  have hpoint (x : G) : a x+b x=π x+π x := congrFun hmid x
  constructor <;> intro x
  · have ha' := ha.2.2 x (f-x)
    have hb' := hb.2.2 x (f-x)
    simp only [add_sub_cancel] at ha' hb'
    rw [ha.2.1] at ha'
    rw [hb.2.1] at hb'
    linarith [hpoint x,hpoint (f-x),hπ x]
  · have ha' := ha.2.2 x (f-x)
    have hb' := hb.2.2 x (f-x)
    simp only [add_sub_cancel] at ha' hb'
    rw [ha.2.1] at ha'
    rw [hb.2.1] at hb'
    linarith [hpoint x,hpoint (f-x),hπ x]

theorem finite_minimal_profile_kernel_criterion [Fintype G] (f : G) (π : G → ℝ)
    (hπ : MinimalProfile f π) :
    MidpointExtreme (MinimalProfile f) π ↔
      ∀ w : G → ℝ, w 0=0 → w f=0 →
        (∀ x y, π x+π y=π (x+y) → w x+w y=w (x+y)) → w=0 := by
  rw [←finite_profile_kernel_criterion f π hπ.1]
  constructor
  · intro he a b ha hb hmid
    have hs := midpoint_inherits_symmetry f π a b hπ.2 ha hb hmid
    exact he a b ⟨ha,hs.1⟩ ⟨hb,hs.2⟩ hmid
  · intro he a b ha hb hmid
    exact he a b ha.1 hb.1 hmid

end Equivariant
