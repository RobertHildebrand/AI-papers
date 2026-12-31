import Equivariant.TriangleSides
import Equivariant.FilteredEdgeAgreement
import Equivariant.TriangleIntersections

namespace Equivariant

lemma filtered_boundary_edge_value (m q : ℕ) (s : ℝ) (i j k l : ℤ) (b : Bool)
    (u v : Point → ℝ) (side : TriangleSide) (d : EdgeDirection) (r : Bool)
    (hchart : ∀ t, trianglePoint q i j b (sidePoint side t)=edgePoint q k l d (edgeParameter r t))
    (hFB : FilteredBoundary m s (u ∘ trianglePoint q i j b) (v ∘ trianglePoint q i j b))
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    v (trianglePoint q i j b (sidePoint side t))=
      traceFilter m s (u ∘ edgePoint q k l d) (edgeParameter r t) := by
  have he : boundaryTrace side (u ∘ trianglePoint q i j b)=
      (u ∘ edgePoint q k l d) ∘ edgeParameter r := by
    funext t
    simp only [boundaryTrace_sidePoint,Function.comp_apply,hchart]
  have hv := hFB side t ht
  rw [he,traceFilter_orientation] at hv
  simpa only [boundaryTrace_sidePoint,Function.comp_apply] using hv

/-- All local reconstructions using the common boundary filter agree on
all overlaps, with no additional compatibility assumption. -/
theorem filtered_triangle_agreement (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q)
    (s : ℝ) (u : Point → ℝ) (f : TriangleIndex → Point → ℝ)
    (hFB : ∀ n, FilteredBoundary m s (u ∘ trianglePoint q n.1.1 n.1.2 n.2)
      (f n ∘ trianglePoint q n.1.1 n.1.2 n.2)) :
    ∀ n k x, x ∈ indexedTriangle q n → x ∈ indexedTriangle q k → f n x=f k x := by
  intro n k x hn hk
  by_cases he : n=k
  · rw [he]
  have hf := indexedTriangle_intersection_frontier q hq n k he x hn hk
  obtain ⟨a,t,ht,hxt⟩ := triangle_frontier_side q hq n.1.1 n.1.2 n.2 x hf.1
  obtain ⟨b,r,hr,hxr⟩ := triangle_frontier_side q hq k.1.1 k.1.2 k.2 x hf.2
  obtain ⟨i,j,d,c,hc⟩ := triangle_side_is_edge q n.1.1 n.1.2 n.2 a
  obtain ⟨i',j',d',c',hc'⟩ := triangle_side_is_edge q k.1.1 k.1.2 k.2 b
  have hv := filtered_boundary_edge_value m q s _ _ i j _ u (f n) a d c hc (hFB n) t ht
  have hw := filtered_boundary_edge_value m q s _ _ i' j' _ u (f k) b d' c' hc' (hFB k) r hr
  rw [hxt] at hv
  rw [hxr] at hw
  rw [hv,hw]
  apply filtered_edge_agreement m q hm hq s u i j i' j' d d' _ _
    (edgeParameter_mem c ht) (edgeParameter_mem c' hr)
  rw [←hc,←hc',hxt,hxr]

/-- Canonical local replacements now glue to a genuine global refined
piecewise-affine function; boundary agreement has been discharged. -/
theorem filtered_triangle_gluing (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q)
    (s : ℝ) (u : Point → ℝ) (f : TriangleIndex → Point → ℝ)
    (hlocal : ∀ n, PiecewiseAffineOn (m*q) (indexedTriangle q n) (f n))
    (hFB : ∀ n, FilteredBoundary m s (u ∘ trianglePoint q n.1.1 n.1.2 n.2)
      (f n ∘ trianglePoint q n.1.1 n.1.2 n.2)) :
    ∃ g : Point → ℝ, PiecewiseAffine (m*q) g ∧
      (∀ n, Set.EqOn g (f n) (indexedTriangle q n)) ∧
      ∀ h : Point → ℝ, (∀ n, Set.EqOn h (f n) (indexedTriangle q n)) → h=g :=
  refined_triangle_gluing q m hq (by omega) f hlocal (filtered_triangle_agreement m q hm hq s u f hFB)

end Equivariant
