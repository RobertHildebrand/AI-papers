import Equivariant.FilteredCanonical
import Equivariant.FiberCanonical
import Equivariant.TriangleGridVertices

namespace Equivariant

/-- Canonical preservation and zero-trace preservation retain all three
possible directional fiber conditions. -/
theorem filtered_parallel_fibers (m : ℕ) (hm : 3 ≤ m) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (u v : Point → ℝ) (hz : ZeroTriangleVertices u)
    (hFB : FilteredBoundary m s u v) (hP : PreservesCanonical u v)
    (d : EdgeDirection) (hf : ParallelFibers d standardTriangle u) :
    ParallelFibers d standardTriangle v := by
  obtain ⟨hc,hzedge⟩ := (parallel_fibers_canonical d u hz.1 hz.2.1).mp hf
  have hvertices := hFB.vertex_zero hm
  apply (parallel_fibers_canonical d v hvertices.1 hvertices.2.1).mpr
  cases d
  · exact ⟨hP.1 hc,hFB.zero_trace hs .bottom hzedge⟩
  · exact ⟨hP.1 hc,hFB.zero_trace hs .left hzedge⟩
  · exact ⟨hP.2.1 hc,hFB.zero_trace hs .diagonal hzedge⟩

theorem filtered_grid_parallel_fibers (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (i j : ℤ) (b : Bool) (u v : Point → ℝ)
    (hz : ∀ x, OnGrid q x → u x=0)
    (hFB : FilteredBoundary m s (u ∘ trianglePoint q i j b) (v ∘ trianglePoint q i j b))
    (hP : PreservesCanonical (u ∘ trianglePoint q i j b) (v ∘ trianglePoint q i j b))
    (d : EdgeDirection) (hf : ParallelFibers d (triangle q i j b) u) :
    ParallelFibers d (triangle q i j b) v := by
  rw [parallel_fibers_trianglePoint q hq] at hf ⊢
  exact filtered_parallel_fibers m hm s hs _ _ (trianglePoint_zero_vertices q i j b u hz) hFB hP d hf

lemma FilteredBoundary.transverse {m q : ℕ} {s : ℝ} {i j : ℤ} {b : Bool} {u v : Point → ℝ}
    (h : FilteredBoundary m s (u ∘ trianglePoint q i j b) (v ∘ trianglePoint q i j b))
    (d : EdgeDirection) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    v (triangleTransverse q i j b d t)=traceFilter m s (u ∘ triangleTransverse q i j b d) t := by
  cases d
  · exact h .left t ht
  · exact h .bottom t ht
  · exact h .bottom t ht

end Equivariant
