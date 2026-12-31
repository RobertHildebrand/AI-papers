import Equivariant.AffineTriangleSymmetry
import Equivariant.TwoEdgeDomains
import Equivariant.GridArithmetic

namespace Equivariant

noncomputable def triangleCoordinatesAffine (q : ℕ) (i j : ℤ) (b : Bool) : Point →ᵃ[ℝ] Point where
  toFun := triangleCoordinates q i j b
  linear := (orientationSign b*(q:ℝ)) • LinearMap.id
  map_vadd' := by
    intro x y
    ext <;> simp [triangleCoordinates] <;> ring

noncomputable def edgePairChart (q : ℕ) (i j k l : ℤ) (d e : EdgeDirection)
    (r₁ r₂ : Bool) : Point →ᵃ[ℝ] Point where
  toFun x := edgePoint q i j d (edgeParameter r₁ x.1)+edgePoint q k l e (edgeParameter r₂ x.2)
  linear :=
    { toFun x := ((if r₁ then -1 else 1)*x.1/q) • edgeVector d+
        ((if r₂ then -1 else 1)*x.2/q) • edgeVector e
      map_add' := by intro x y; cases r₁ <;> cases r₂ <;> ext <;> simp <;> ring
      map_smul' := by intro c x; cases r₁ <;> cases r₂ <;> ext <;> simp <;> ring }
  map_vadd' := by
    intro x y
    cases r₁ <;> cases r₂ <;> ext <;> simp [edgePoint,edgeParameter] <;> ring

lemma edgePairChart_injective (q : ℕ) (hq : 0 < q) (i j k l : ℤ) (d e : EdgeDirection)
    (hde : d ≠ e) (r₁ r₂ : Bool) : Function.Injective (edgePairChart q i j k l d e r₁ r₂) := by
  intro x y he
  have hscale := congrArg (fun z : Point => (q:ℝ) • z) he
  change (q:ℝ) • (edgePoint q i j d (edgeParameter r₁ x.1)+edgePoint q k l e (edgeParameter r₂ x.2))=
    (q:ℝ) • (edgePoint q i j d (edgeParameter r₁ y.1)+edgePoint q k l e (edgeParameter r₂ y.2)) at hscale
  rw [edgeSumChart_scale q hq i j k l d e hde,edgeSumChart_scale q hq i j k l d e hde] at hscale
  have hp := (edgeSumChart (i+k,j+l) d e hde).injective hscale
  have h1 := congrArg (fun z : Point => edgeParameter r₁ z.1) hp
  have h2 := congrArg (fun z : Point => edgeParameter r₂ z.2) hp
  exact Prod.ext (by simpa only [edgeParameter_involution] using h1)
    (by simpa only [edgeParameter_involution] using h2)

lemma edgePoint_parameter_endpoint_grid (q : ℕ) (i j : ℤ) (d : EdgeDirection)
    (r : Bool) (t : ℝ) (ht : t=0 ∨ t=1) : OnGrid q (edgePoint q i j d (edgeParameter r t)) := by
  rcases ht with rfl | rfl <;> cases r
  · exact (edgePoint_endpoints q i j d).1
  · simpa [edgeParameter] using (edgePoint_endpoints q i j d).2
  · exact (edgePoint_endpoints q i j d).2
  · simpa [edgeParameter] using (edgePoint_endpoints q i j d).1

/-- The normalized two-edge chart differs from the fixed triangle chart
only by one of the six vertex permutations. -/
theorem edgePairChart_symmetry (q : ℕ) (hq : 0 < q) (i j k l a b : ℤ)
    (d e : EdgeDirection) (hde : d ≠ e) (o r₁ r₂ : Bool)
    (hdom : ∀ s t, edgePairChart q i j k l d e r₁ r₂ (s,t) ∈ triangle q a b o ↔
      (s,t) ∈ standardTriangle) :
    ∃ n : Fin 6, ∀ x, edgePairChart q i j k l d e r₁ r₂ x=
      trianglePoint q a b o (triangleSymmetry n x) := by
  let F := (triangleCoordinatesAffine q a b o).comp (edgePairChart q i j k l d e r₁ r₂)
  have hinj : Function.Injective F := by
    intro x y he
    apply edgePairChart_injective q hq i j k l d e hde r₁ r₂
    have he' := congrArg (trianglePoint q a b o) he
    change trianglePoint q a b o (triangleCoordinates q a b o _)=
      trianglePoint q a b o (triangleCoordinates q a b o _) at he'
    simpa only [trianglePoint_coordinates q hq] using he'
  have hv : ∀ x ∈ ({(0,0),(1,0),(0,1)} : Set Point), OnGrid 1 (F x) ∧ F x ∈ standardTriangle := by
    intro x hx
    have hxT : x ∈ standardTriangle := by rcases hx with rfl | rfl | rfl <;> norm_num [standardTriangle]
    have hx1 : x.1=0 ∨ x.1=1 := by rcases hx with rfl | rfl | rfl <;> simp
    have hx2 : x.2=0 ∨ x.2=1 := by rcases hx with rfl | rfl | rfl <;> simp
    exact ⟨triangleCoordinates_grid q hq a b o
      ((edgePoint_parameter_endpoint_grid q i j d r₁ x.1 hx1).add
        (edgePoint_parameter_endpoint_grid q k l e r₂ x.2 hx2)),
      triangleCoordinates_mem q hq a b o ((hdom x.1 x.2).mpr hxT)⟩
  obtain ⟨n,hn⟩ := affine_triangle_symmetry F hinj hv
  refine ⟨n,?_⟩
  intro x
  have he := congrArg (trianglePoint q a b o) (hn x)
  change trianglePoint q a b o (triangleCoordinates q a b o _)=_ at he
  simpa only [trianglePoint_coordinates q hq] using he

end Equivariant
