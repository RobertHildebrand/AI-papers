import Equivariant.AffineTriangles

namespace Equivariant

/-- Grid vertices are enough to force an affine coarse-triangle profile to
vanish. The integer nature of all three actual vertices is checked here. -/
theorem affine_grid_triangle_zero (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool)
    (u : Point → ℝ) (g : Point →ₗ[ℝ] ℝ) (c : ℝ)
    (haff : ∀ x ∈ triangle q i j b, u x=g x+c)
    (hzero : ∀ x, OnGrid q x → u x=0) :
    ∀ x ∈ triangle q i j b, u x=0 := by
  let s : ℝ := if b then 1 else -1
  have hs : s ≠ 0 := by cases b <;> norm_num [s]
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  let L : Point ≃ₗ[ℝ] Point := LinearEquiv.smulOfNeZero ℝ Point (s/q) (div_ne_zero hs hq0)
  let v : Point := ((i:ℝ)/q,(j:ℝ)/q)
  have he : triangle q i j b=(fun y => v+L y) '' standardTriangle := by
    unfold triangle
    congr 1
    funext x
    ext
    · change ((i:ℝ)+s*x.1)/q = (i:ℝ)/q+(s/q)*x.1
      ring
    · change ((j:ℝ)+s*x.2)/q = (j:ℝ)/q+(s/q)*x.2
      ring
  have hv : OnGrid q v := ⟨i,j,rfl⟩
  have hv1 : OnGrid q (v+L (1,0)) := by
    cases b
    · refine ⟨i-1,j,?_⟩
      ext <;> simp [v,L,s,LinearEquiv.smulOfNeZero_apply] <;> push_cast <;> ring
    · refine ⟨i+1,j,?_⟩
      ext <;> simp [v,L,s,LinearEquiv.smulOfNeZero_apply] <;> push_cast <;> ring
  have hv2 : OnGrid q (v+L (0,1)) := by
    cases b
    · refine ⟨i,j-1,?_⟩
      ext <;> simp [v,L,s,LinearEquiv.smulOfNeZero_apply] <;> push_cast <;> ring
    · refine ⟨i,j+1,?_⟩
      ext <;> simp [v,L,s,LinearEquiv.smulOfNeZero_apply] <;> push_cast <;> ring
  rw [he] at haff ⊢
  exact affine_triangle_zero L v u g c haff (hzero v hv)
    (hzero _ hv1) (hzero _ hv2)

end Equivariant
