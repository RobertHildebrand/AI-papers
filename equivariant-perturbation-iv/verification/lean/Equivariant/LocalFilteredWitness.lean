import Equivariant.TriangleGridVertices
import Equivariant.FilteredUniqueness

namespace Equivariant

/-- A canonical triangle can be replaced on the actual refined mesh while
preserving its filtered edge data, all canonical conditions, and coarse
vertex zeros. No compatibility with other triangles is assumed here. -/
theorem local_filtered_reconstruction (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (i j : ℤ) (b : Bool) (u : Point → ℝ)
    (hu : ContinuousOn u (triangle q i j b))
    (hz : ∀ x, OnGrid q x → u x=0)
    (hc : HasCanonicalVertex (u ∘ trianglePoint q i j b)) :
    ∃ v : Point → ℝ, PiecewiseAffineOn (m*q) (triangle q i j b) v ∧
      FilteredBoundary m s (u ∘ trianglePoint q i j b) (v ∘ trianglePoint q i j b) ∧
      PreservesCanonical (u ∘ trianglePoint q i j b) (v ∘ trianglePoint q i j b) ∧
      (∀ x ∈ triangle q i j b, OnGrid q x → v x=0) := by
  have huc : ContinuousOn (u ∘ trianglePoint q i j b) standardTriangle :=
    hu.comp (by unfold trianglePoint; fun_prop) (fun x hx => trianglePoint_mem q i j b x hx)
  obtain ⟨w,hw,hFB,hP⟩ := filtered_canonical_reconstruction m hm s hs
    (u ∘ trianglePoint q i j b) huc (trianglePoint_zero_vertices q i j b u hz) hc
  have he : (w ∘ triangleCoordinates q i j b) ∘ trianglePoint q i j b=w := by
    funext x
    simp only [Function.comp_apply,triangleCoordinates_point q hq]
  refine ⟨w ∘ triangleCoordinates q i j b,
    piecewiseAffineOn_triangleCoordinates m q (by omega) hq i j b w hw,?_,?_,?_⟩
  · rwa [he]
  · rwa [he]
  · exact triangleCoordinates_zero_grid q hq i j b w (hFB.vertex_zero hm)

/-- A surviving sample has a concrete certificate on G_(mq), in the same
coarse triangle. Together with reconstruction this supplies local detection. -/
theorem local_filtered_detection (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q)
    (s : ℝ) (i j : ℤ) (b : Bool) (u v : Point → ℝ)
    (hFB : FilteredBoundary m s (u ∘ trianglePoint q i j b) (v ∘ trianglePoint q i j b))
    (side : TriangleSide) (hn : u (trianglePoint q i j b (sidePoint side s)) ≠ 0) :
    ∃ z ∈ triangle q i j b, OnGrid (m*q) z ∧ v z ≠ 0 := by
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 1/(m:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,by apply (div_le_one (by linarith)).mpr; linarith⟩
  refine ⟨trianglePoint q i j b (sidePoint side (1/(m:ℝ))),
    trianglePoint_mem q i j b _ (sidePoint_mem side ht),
    trianglePoint_refined_side m q (by omega) hq i j b side,?_⟩
  have hsample : boundaryTrace side (u ∘ trianglePoint q i j b) s ≠ 0 := by
    simpa only [boundaryTrace_sidePoint,Function.comp_apply] using hn
  simpa only [boundaryTrace_sidePoint,Function.comp_apply] using
    filtered_boundary_nonzero hm hFB side hsample

end Equivariant
