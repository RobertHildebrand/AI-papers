import Equivariant.IntervalTransfer
import Equivariant.TriangleDomains
import Equivariant.GridTriangleRigidity

namespace Equivariant

/-- A valid additive relation on three coarse triangles forces every
participating profile to vanish. The sole external mathematical hypothesis
is the precisely stated convex-domain interval lemma; convexity, interior,
projections, and zero-vertex rigidity are all derived in Lean. -/
theorem three_triangle_relation_zero (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (b₁ b₂ b₃ : Bool)
    (hv : (FaceTriple.mk (.triangle i₁ j₁ b₁) (.triangle i₂ j₂ b₂)
      (.triangle i₃ j₃ b₃)).Valid q)
    (u : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ triangle q i₁ j₁ b₁, ∀ y ∈ triangle q i₂ j₂ b₂,
      x+y ∈ triangle q i₃ j₃ b₃ → u x+u y=u (x+y)) :
    (∀ x ∈ triangle q i₁ j₁ b₁, u x=0) ∧
    (∀ x ∈ triangle q i₂ j₂ b₂, u x=0) ∧
    (∀ x ∈ triangle q i₃ j₃ b₃, u x=0) := by
  let e : Point ≃L[ℝ] Space 2 :=
    (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv
  obtain ⟨g,α,β,γ,hα,hβ,hγ⟩ := interval_on_convex_sets interval 2 e u u u hu hu hu
    (triangle q i₁ j₁ b₁) (triangle q i₂ j₂ b₂) (triangle q i₃ j₃ b₃)
    (triangle_convex q hq _ _ _) (triangle_convex q hq _ _ _)
    (triangle_convex q hq _ _ _) (triangle_interior_nonempty q hq _ _ _)
    (triangle_interior_nonempty q hq _ _ _) (triangle_interior_nonempty q hq _ _ _) hv hadd
  exact ⟨affine_grid_triangle_zero q hq _ _ _ u g α hα hz,
    affine_grid_triangle_zero q hq _ _ _ u g β hβ hz,
    affine_grid_triangle_zero q hq _ _ _ u g γ hγ hz⟩

/-- Thus replacing a three-triangle equation by three zero-face constraints
is an equivalence, not merely a necessary condition. -/
theorem three_triangle_relation_iff (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (b₁ b₂ b₃ : Bool)
    (hv : (FaceTriple.mk (.triangle i₁ j₁ b₁) (.triangle i₂ j₂ b₂)
      (.triangle i₃ j₃ b₃)).Valid q)
    (u : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0) :
    (∀ x ∈ triangle q i₁ j₁ b₁, ∀ y ∈ triangle q i₂ j₂ b₂,
      x+y ∈ triangle q i₃ j₃ b₃ → u x+u y=u (x+y)) ↔
    (∀ x ∈ triangle q i₁ j₁ b₁, u x=0) ∧
    (∀ x ∈ triangle q i₂ j₂ b₂, u x=0) ∧
    (∀ x ∈ triangle q i₃ j₃ b₃, u x=0) := by
  constructor
  · exact three_triangle_relation_zero interval q hq _ _ _ _ _ _ _ _ _ hv u hu hz
  · rintro ⟨hI,hJ,hK⟩ x hx y hy hxy
    rw [hI x hx,hJ y hy,hK (x+y) hxy,add_zero]

end Equivariant
