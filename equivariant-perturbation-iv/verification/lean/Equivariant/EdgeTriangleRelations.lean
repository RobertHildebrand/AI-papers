import Equivariant.SegmentTransfer
import Equivariant.TriangleDomains
import Equivariant.EdgeGeometry

namespace Equivariant

lemma edge_segment_carrier (q : ℕ) (i j : ℤ) (d : EdgeDirection) :
    (GridFace.edge i j d).carrier q=
      segmentCarrier ((i:ℝ)/q,(j:ℝ)/q) ((1/(q:ℝ)) • edgeVector d) := by
  simp only [GridFace.carrier,segmentCarrier,smul_smul,div_eq_mul_inv,one_mul]

/-- Complete necessity of the directional edge--triangle--triangle
reduction on the actual mesh. The edge vanishes and BOTH triangles are
constant on EVERY parallel fiber, including the boundary. The only
external mathematical hypothesis is the convex-domain interval lemma. -/
theorem edge_triangle_triangle_fibers (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ)
    (d : EdgeDirection) (b₂ b₃ : Bool)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.triangle i₂ j₂ b₂) (.triangle i₃ j₃ b₃)).Valid q)
    (u : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q,
      ∀ y ∈ triangle q i₂ j₂ b₂, x+y ∈ triangle q i₃ j₃ b₃ → u x+u y=u (x+y)) :
    (∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q, u x=0) ∧
    (∀ x ∈ triangle q i₂ j₂ b₂, ∀ y ∈ triangle q i₂ j₂ b₂,
      x-y ∈ Submodule.span ℝ ({edgeVector d} : Set Point) → u x=u y) ∧
    (∀ x ∈ triangle q i₃ j₃ b₃, ∀ y ∈ triangle q i₃ j₃ b₃,
      x-y ∈ Submodule.span ℝ ({edgeVector d} : Set Point) → u x=u y) := by
  let p : Point := ((i₁:ℝ)/q,(j₁:ℝ)/q)
  let v : Point := (1/(q:ℝ)) • edgeVector d
  let e : Point ≃L[ℝ] Space 2 :=
    (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv
  have hcar : (GridFace.edge i₁ j₁ d).carrier q=segmentCarrier p v :=
    edge_segment_carrier q i₁ j₁ d
  have hv' : ValidSets (segmentCarrier p v) (triangle q i₂ j₂ b₂) (triangle q i₃ j₃ b₃) := by
    rw [←hcar]
    exact hv
  have hp : u p=0 := hz p ⟨i₁,j₁,rfl⟩
  have hpv : u (p+v)=0 := hz _ (edgePoint_endpoints q i₁ j₁ d).2
  have h := interval_segment_sets interval 2 e p v
    (triangle q i₂ j₂ b₂) (triangle q i₃ j₃ b₃)
    (triangle_convex q hq _ _ _) (triangle_convex q hq _ _ _)
    (triangle_interior_nonempty q hq _ _ _) (triangle_interior_nonempty q hq _ _ _)
    hv' u u u hu hu hu hp hpv
    (fun x hx y hy hxy => hadd x (hcar.symm ▸ hx) y hy hxy)
  have hvspan : Submodule.span ℝ ({v} : Set Point)=
      Submodule.span ℝ ({edgeVector d} : Set Point) :=
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by positivity)) _
  rwa [←hcar,hvspan] at h

end Equivariant
