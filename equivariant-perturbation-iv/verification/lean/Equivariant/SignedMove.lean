import Equivariant.Geometry

namespace Equivariant

structure SignedMove where
  sign : ℝ
  shift : Point
  sign_cases : sign=1 ∨ sign= -1

namespace SignedMove

def apply (g : SignedMove) (x : Point) : Point := g.sign • x + g.shift

lemma sign_sq (g : SignedMove) : g.sign*g.sign=1 := by
  rcases g.sign_cases with h | h <;> rw [h] <;> norm_num

def identity : SignedMove := ⟨1,0,Or.inl rfl⟩

def inverse (g : SignedMove) : SignedMove :=
  ⟨g.sign, -(g.sign • g.shift), g.sign_cases⟩

/-- `compose g h` first applies h, then g. -/
def compose (g h : SignedMove) : SignedMove :=
  ⟨g.sign*h.sign,g.sign • h.shift+g.shift,by
    rcases g.sign_cases with hg | hg <;> rcases h.sign_cases with hh | hh <;>
      simp [hg,hh]⟩

lemma identity_apply (x : Point) : identity.apply x=x := by simp [identity,apply]

lemma compose_apply (g h : SignedMove) (x : Point) :
    (compose g h).apply x=g.apply (h.apply x) := by
  simp only [compose,apply,smul_add,mul_smul]
  module

lemma inverse_apply (g : SignedMove) (x : Point) : g.inverse.apply (g.apply x)=x := by
  simp only [inverse,apply,smul_add,←mul_smul,g.sign_sq,one_smul]
  module

lemma apply_inverse (g : SignedMove) (x : Point) : g.apply (g.inverse.apply x)=x := by
  simp only [inverse,apply,smul_add,smul_neg,←mul_smul,g.sign_sq,one_smul]
  module

lemma inverse_image_eq {A B : Set Point} (g : SignedMove)
    (h : g.apply '' A=B) : g.inverse.apply '' B=A := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [←h] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    simpa only [g.inverse_apply] using hz
  · intro hx
    refine ⟨g.apply x,?_,g.inverse_apply x⟩
    rw [←h]
    exact ⟨x,hx,rfl⟩

lemma compose_image_eq {A B C : Set Point} (g h : SignedMove)
    (hh : h.apply '' A=B) (hg : g.apply '' B=C) :
    (compose g h).apply '' A=C := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [compose_apply,←hg]
    refine ⟨h.apply x,?_,rfl⟩
    rw [←hh]
    exact ⟨x,hx,rfl⟩
  · intro hz
    rw [←hg] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [←hh] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,hx,compose_apply g h x⟩

lemma continuous_apply (g : SignedMove) : Continuous g.apply := by
  unfold apply
  fun_prop

/-- Copy the root function using the inverse spatial map and the same sign. -/
def copy (g : SignedMove) (u : Point → ℝ) (x : Point) : ℝ :=
  g.sign*u (g.inverse.apply x)

lemma copy_apply (g : SignedMove) (u : Point → ℝ) (x : Point) :
    g.copy u (g.apply x)=g.sign*u x := by rw [copy,g.inverse_apply]

lemma copy_continuousOn (g : SignedMove) (u : Point → ℝ) (A B : Set Point)
    (hu : ContinuousOn u A) (hmap : g.apply '' A=B) : ContinuousOn (g.copy u) B := by
  apply continuousOn_const.mul
  apply hu.comp g.inverse.continuous_apply.continuousOn
  intro x hx
  have he := g.inverse_image_eq hmap
  rw [←he]
  exact ⟨x,hx,rfl⟩

end SignedMove

/-- Every path in the undirected equivalence closure of the identifications
has a composed signed transport. This replaces a separate spanning-tree
construction; arbitrary path choices will later be shown consistent. -/
theorem path_signed_transport {ι : Type*} (K : ι → Set Point) (r : ι → ι → Prop)
    (hedge : ∀ i j, r i j → ∃ g : SignedMove, g.apply '' K i=K j)
    {i j : ι} (hpath : Relation.EqvGen r i j) :
    ∃ g : SignedMove, g.apply '' K i=K j := by
  induction hpath with
  | rel i j hij => exact hedge i j hij
  | refl i =>
      refine ⟨SignedMove.identity,?_⟩
      have he : SignedMove.identity.apply = id := by funext x; exact SignedMove.identity_apply x
      rw [he,Set.image_id]
  | symm i j h ih =>
      obtain ⟨g,hg⟩ := ih
      exact ⟨g.inverse,g.inverse_image_eq hg⟩
  | trans i j k h1 h2 ih1 ih2 =>
      obtain ⟨g,hg⟩ := ih1
      obtain ⟨h,hh⟩ := ih2
      exact ⟨h.compose g,h.compose_image_eq g hg hh⟩

end Equivariant
