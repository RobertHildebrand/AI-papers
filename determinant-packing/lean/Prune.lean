import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
open Set
namespace Candidates
variable {n : ℕ} {H C : Set (Fin n → ℝ)}

/-- No full-dimensionality or nonemptiness is needed. -/
theorem generate (compact : IsCompact H) (cv : Convex ℝ H) (fin : C.Finite)
    (inside : C ⊆ H) (covers : H.extremePoints ℝ ⊆ C) :
    convexHull ℝ C = H := by
  refine (convexHull_min inside cv).antisymm ?_
  have incl := convexHull_mono (𝕜 := ℝ) covers
  have h := closure_minimal incl (show IsCompact (convexHull ℝ C) from fin.isCompact_convexHull ℝ).isClosed
  rwa [closure_convexHull_extremePoints compact cv] at h

theorem prune (compact : IsCompact H) (cv : Convex ℝ H) (fin : C.Finite)
    (inside : C ⊆ H) (covers : H.extremePoints ℝ ⊆ C) :
    {x ∈ C | x ∉ convexHull ℝ (C \ {x})} = H.extremePoints ℝ := by
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    by_contra h
    have he : H.extremePoints ℝ ⊆ C \ {x} := by
      intro y hy
      exact ⟨covers hy,fun e => h ((show y = x from e) ▸ hy)⟩
    exact hn (by rw [generate compact cv (fin.subset sdiff_subset)
      (sdiff_subset.trans inside) he]; exact inside hx)
  · intro hx
    refine ⟨covers hx,fun h => ?_⟩
    exact (cv.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2
      (convexHull_mono (sdiff_subset_sdiff_left inside) h)
#print axioms generate
#print axioms prune
end Candidates
