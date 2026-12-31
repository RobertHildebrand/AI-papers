import Equivariant.TriangleRigidity

namespace Equivariant

/-- The rigidity lemma transported to any invertible affine image of T.
This covers all coarse triangles, including either orientation. -/
theorem affine_triangle_signed_selfmap (L : Point ≃ₗ[ℝ] Point) (v : Point)
    (s : ℝ) (d : Point) (hs : s = 1 ∨ s = -1)
    (h : ∀ x ∈ (fun y => v + L y) '' standardTriangle,
      s • x + d ∈ (fun y => v + L y) '' standardTriangle) :
    s = 1 ∧ d = 0 := by
  let δ := L.symm (s • v + d - v)
  have hn : ∀ x ∈ standardTriangle, s • x + δ ∈ standardTriangle := by
    intro x hx
    obtain ⟨y, hy, he⟩ := h (v + L x) ⟨x, hx, rfl⟩
    dsimp only at he
    have hLy : L y = s • (v + L x) + d - v := by
      rw [← he]
      module
    have heq : y = s • x + δ := by
      apply L.injective
      rw [hLy]
      simp only [δ, map_add, map_smul, LinearEquiv.apply_symm_apply]
      module
    rwa [← heq]
  obtain ⟨hsone, hz⟩ := triangle_signed_selfmap s δ hs hn
  refine ⟨hsone, ?_⟩
  have hz' : L.symm d = 0 := by simpa [δ, hsone] using hz
  apply L.symm.injective
  simpa using hz'

/-- A closed path may end at a translate of its root triangle. Its spatial
sign is still +1, and its displacement is exactly that translation. -/
theorem affine_triangle_cycle (L : Point ≃ₗ[ℝ] Point) (v : Point)
    (s : ℝ) (d z : Point) (hs : s = 1 ∨ s = -1)
    (h : ∀ x ∈ (fun y => v + L y) '' standardTriangle,
      s • x + d ∈ (fun y => y + z) '' ((fun y => v + L y) '' standardTriangle)) :
    s = 1 ∧ d = z := by
  have hself : ∀ x ∈ (fun y => v + L y) '' standardTriangle,
      s • x + (d-z) ∈ (fun y => v + L y) '' standardTriangle := by
    intro x hx
    obtain ⟨y, hy, he⟩ := h x hx
    dsimp only at he
    have heq : s • x + (d-z) = y := by rw [← add_sub_assoc, ← he]; module
    rwa [heq]
  obtain ⟨hsone, hz⟩ := affine_triangle_signed_selfmap L v s (d-z) hs hself
  exact ⟨hsone, sub_eq_zero.mp hz⟩

/-- Once a path has the spatial cycle property, its value relation is
automatic by integer periodicity. No negative identity cycle remains. -/
theorem periodic_cycle_value (u : Point → ℝ) (hu : Periodic u)
    (L : Point ≃ₗ[ℝ] Point) (v : Point) (s : ℝ) (d : Point)
    (i j : ℤ) (hs : s = 1 ∨ s = -1)
    (h : ∀ x ∈ (fun y => v + L y) '' standardTriangle,
      s • x + d ∈ (fun y => y + ((i : ℝ), (j : ℝ))) ''
        ((fun y => v + L y) '' standardTriangle)) :
    ∀ x : Point, u (s • x + d) = s * u x := by
  obtain ⟨hsone, hd⟩ := affine_triangle_cycle L v s d ((i : ℝ), (j : ℝ)) hs h
  subst s
  subst d
  intro x
  simpa using hu x i j

end Equivariant
