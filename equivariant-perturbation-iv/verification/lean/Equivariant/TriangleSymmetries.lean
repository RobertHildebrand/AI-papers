import Equivariant.CanonicalCongruence
import Equivariant.TriangleGridVertices

namespace Equivariant

def triangleSymmetry : Fin 6 → Point → Point
  | 0 => id
  | 1 => swapPoint
  | 2 => mirrorPoint
  | 3 => mirrorPoint ∘ swapPoint
  | 4 => swapPoint ∘ mirrorPoint
  | 5 => (swapPoint ∘ mirrorPoint) ∘ swapPoint

lemma HasCanonicalVertex.swap {u : Point → ℝ} (h : HasCanonicalVertex u) :
    HasCanonicalVertex (u ∘ swapPoint) := by
  rcases h with h | h | h
  · exact Or.inl ((origin_swap u).mpr h)
  · exact Or.inr (Or.inr ((top_swap u).mpr h))
  · exact Or.inr (Or.inl ((right_swap u).mpr h))

lemma HasCanonicalVertex.mirror {u : Point → ℝ} (h : HasCanonicalVertex u) :
    HasCanonicalVertex (u ∘ mirrorPoint) := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl ((right_mirror u).mpr h))
  · exact Or.inl ((origin_mirror u).mpr h)
  · exact Or.inr (Or.inr ((top_mirror u).mpr h))

lemma triangleSymmetry_mem (k : Fin 6) {x : Point} (hx : x ∈ standardTriangle) :
    triangleSymmetry k x ∈ standardTriangle := by
  fin_cases k
  · exact hx
  · exact swapPoint_mem hx
  · exact mirrorPoint_mem hx
  · exact mirrorPoint_mem (swapPoint_mem hx)
  · exact swapPoint_mem (mirrorPoint_mem hx)
  · exact swapPoint_mem (mirrorPoint_mem (swapPoint_mem hx))

lemma HasCanonicalVertex.symmetry {u : Point → ℝ} (h : HasCanonicalVertex u) (k : Fin 6) :
    HasCanonicalVertex (u ∘ triangleSymmetry k) := by
  fin_cases k
  · exact h
  · exact h.swap
  · exact h.mirror
  · exact h.mirror.swap
  · exact h.swap.mirror
  · exact h.swap.mirror.swap

lemma PreservesCanonical.symmetry {u v : Point → ℝ} (h : PreservesCanonical u v) (k : Fin 6) :
    PreservesCanonical (u ∘ triangleSymmetry k) (v ∘ triangleSymmetry k) := by
  fin_cases k
  · exact h
  · exact h.swap
  · exact h.mirror
  · exact h.mirror.swap
  · exact h.swap.mirror
  · exact h.swap.mirror.swap

lemma FilteredBoundary.symmetry {m : ℕ} {s : ℝ} {u v : Point → ℝ}
    (h : FilteredBoundary m s u v) (k : Fin 6) :
    FilteredBoundary m s (u ∘ triangleSymmetry k) (v ∘ triangleSymmetry k) := by
  fin_cases k
  · exact h
  · exact h.swap
  · exact h.mirror
  · exact h.mirror.swap
  · exact h.swap.mirror
  · exact h.swap.mirror.swap

/-- All six vertex labellings preserve the reconstruction conditions.
Thus the origin/right/top bookkeeping is independent of a chosen ordering. -/
theorem filtered_reconstruction_symmetry {m : ℕ} {s : ℝ} {u v w : Point → ℝ}
    (hcanon : HasCanonicalVertex u) (k : Fin 6)
    (hv : FilteredBoundary m s u v) (pv : PreservesCanonical u v)
    (hw : FilteredBoundary m s (u ∘ triangleSymmetry k) w)
    (pw : PreservesCanonical (u ∘ triangleSymmetry k) w) :
    Set.EqOn w (v ∘ triangleSymmetry k) standardTriangle :=
  filtered_canonical_unique (hcanon.symmetry k) hw (hv.symmetry k) pw (pv.symmetry k)

end Equivariant
