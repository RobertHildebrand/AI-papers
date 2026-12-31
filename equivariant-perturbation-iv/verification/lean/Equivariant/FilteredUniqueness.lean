import Equivariant.FilteredCanonical

namespace Equivariant

/-- Once a canonical vertex is fixed, equal boundary traces determine the
whole triangle. No regularity hypothesis is required for uniqueness. -/
lemma canonical_boundary_unique {v w : Point → ℝ}
    (hv : CanonicalAtOrigin v) (hw : CanonicalAtOrigin w)
    (hb : ∀ side t, t ∈ Set.Icc (0:ℝ) 1 → boundaryTrace side v t=boundaryTrace side w t) :
    Set.EqOn v w standardTriangle := by
  intro x hx
  rcases x with ⟨a,b⟩
  rw [hv a b hx,hw a b hx]
  exact congrArg₂ (· + ·) (hb .bottom a ⟨hx.1,by linarith [hx.2.1,hx.2.2]⟩)
    (hb .left b ⟨hx.2.1,by linarith [hx.1,hx.2.2]⟩)

/-- The filtered reconstruction is independent of which available canonical
vertex was used to construct it. Equality is only asserted on the triangle. -/
theorem filtered_canonical_unique {m : ℕ} {s : ℝ} {u v w : Point → ℝ}
    (hu : HasCanonicalVertex u)
    (hv : FilteredBoundary m s u v) (hw : FilteredBoundary m s u w)
    (pv : PreservesCanonical u v) (pw : PreservesCanonical u w) :
    Set.EqOn v w standardTriangle := by
  have origin_case : ∀ {a b c : Point → ℝ}, CanonicalAtOrigin a →
      FilteredBoundary m s a b → FilteredBoundary m s a c →
      PreservesCanonical a b → PreservesCanonical a c → Set.EqOn b c standardTriangle := by
    intro a b c ha hb hc pb pc
    apply canonical_boundary_unique (pb.1 ha) (pc.1 ha)
    intro side t ht
    exact (hb side t ht).trans (hc side t ht).symm
  rcases hu with h | h | h
  · exact origin_case h hv hw pv pw
  · have he := origin_case ((origin_mirror u).mpr h) hv.mirror hw.mirror pv.mirror pw.mirror
    intro x hx
    simpa only [Function.comp_apply,mirrorPoint_involution] using he (mirrorPoint_mem hx)
  · have hright := (right_swap u).mpr h
    have he := origin_case ((origin_mirror (u ∘ swapPoint)).mpr hright)
      hv.swap.mirror hw.swap.mirror pv.swap.mirror pw.swap.mirror
    intro x hx
    simpa only [Function.comp_apply,mirrorPoint_involution,swapPoint] using
      he (mirrorPoint_mem (swapPoint_mem hx))

/-- A single nonzero boundary sample survives reconstruction at a refined
boundary node. This is the local nonvanishing certificate. -/
theorem filtered_boundary_nonzero {m : ℕ} (hm : 3 ≤ m) {s : ℝ} {u v : Point → ℝ}
    (h : FilteredBoundary m s u v) (side : TriangleSide)
    (hn : boundaryTrace side u s ≠ 0) : boundaryTrace side v (1/(m:ℝ)) ≠ 0 := by
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 1/(m:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,by apply (div_le_one (by linarith)).mpr; linarith⟩
  rw [h side _ ht,(traceFilter_samples m hm s (boundaryTrace side u)).1]
  exact hn

end Equivariant
