import Equivariant.SignedTriangleChart

namespace Equivariant

lemma SignedMove.inverse_value_equation (g : SignedMove) (A B : Set Point)
    (hmap : g.apply '' A=B) (u : Point → ℝ)
    (he : ∀ x ∈ A, u (g.apply x)=g.sign*u x) :
    ∀ y ∈ B, u (g.inverse.apply y)=g.inverse.sign*u y := by
  intro y hy
  rw [←hmap] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [g.inverse_apply,he x hx]
  change u x=g.sign*(g.sign*u x)
  rw [←mul_assoc,g.sign_sq,one_mul]

/-- Canonical availability is an invariant of each undirected signed
component, not merely of forward paths. -/
theorem canonical_vertex_signed_iff (q : ℕ) (hq : 0 < q) (i j k l : ℤ) (b c : Bool)
    (g : SignedMove) (hg : OnGrid q g.shift)
    (hmap : g.apply '' triangle q i j b=triangle q k l c)
    (u : Point → ℝ) (he : ∀ x ∈ triangle q i j b, u (g.apply x)=g.sign*u x) :
    HasCanonicalVertex (u ∘ trianglePoint q i j b) ↔ HasCanonicalVertex (u ∘ trianglePoint q k l c) := by
  have hm : Set.MapsTo g.apply (triangle q i j b) (triangle q k l c) := by
    intro x hx
    rw [←hmap]
    exact ⟨x,hx,rfl⟩
  have hinv := g.inverse_image_eq hmap
  have hm' : Set.MapsTo g.inverse.apply (triangle q k l c) (triangle q i j b) := by
    intro x hx
    rw [←hinv]
    exact ⟨x,hx,rfl⟩
  have hgrid : OnGrid q g.inverse.shift := (hg.signed g.sign g.sign_cases).neg
  exact ⟨canonical_vertex_signed_transport q hq i j k l b c g hg hm u he,
    canonical_vertex_signed_transport q hq k l i j c b g.inverse hgrid hm' u
      (g.inverse_value_equation _ _ hmap u he)⟩

end Equivariant
