import Equivariant.TriangleSymmetries

namespace Equivariant

lemma affineMap_two_coordinates (F : Point →ᵃ[ℝ] Point) (x : Point) :
    F x=F (0,0)+x.1 • (F (1,0)-F (0,0))+x.2 • (F (0,1)-F (0,0)) := by
  have hd (z : Point) : F z=F.linear z+F (0,0) := by
    have he := F.map_vadd (0,0) z
    change F (z+(0,0))=F.linear z+F (0,0) at he
    have hz : z+((0,0):Point)=z := by ext <;> simp
    rwa [hz] at he
  have h1 : F.linear (1,0)=F (1,0)-F (0,0) := by rw [hd]; abel
  have h2 : F.linear (0,1)=F (0,1)-F (0,0) := by rw [hd]; abel
  have hx : x=x.1 • ((1,0):Point)+x.2 • ((0,1):Point) := by ext <;> simp
  calc
    F x=F.linear (x.1 • ((1,0):Point)+x.2 • ((0,1):Point))+F (0,0) := by
      rw [←hx]; exact hd x
    _= _ := by rw [map_add,map_smul,map_smul,h1,h2]; abel

/-- An injective affine map taking the three vertices to integer points
of T is exactly one of its six vertex permutations. This supplies the
bridge from geometric charts to the checked canonical vertex formulas. -/
theorem affine_triangle_symmetry (F : Point →ᵃ[ℝ] Point)
    (hinj : Function.Injective F)
    (hv : ∀ x ∈ ({(0,0),(1,0),(0,1)} : Set Point), OnGrid 1 (F x) ∧ F x ∈ standardTriangle) :
    ∃ k : Fin 6, ∀ x, F x=triangleSymmetry k x := by
  have h0 := unit_grid_triangle_vertices (hv (0,0) (by simp)).1 (hv (0,0) (by simp)).2
  have h1 := unit_grid_triangle_vertices (hv (1,0) (by simp)).1 (hv (1,0) (by simp)).2
  have h2 := unit_grid_triangle_vertices (hv (0,1) (by simp)).1 (hv (0,1) (by simp)).2
  have hn01 : F (0,0) ≠ F (1,0) := by intro h; have he := hinj h; norm_num at he
  have hn02 : F (0,0) ≠ F (0,1) := by intro h; have he := hinj h; norm_num at he
  have hn12 : F (1,0) ≠ F (0,1) := by intro h; have he := hinj h; norm_num at he
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  all_goals try { exfalso; apply hn01; rw [h0,h1] }
  all_goals try { exfalso; apply hn02; rw [h0,h2] }
  all_goals try { exfalso; apply hn12; rw [h1,h2] }
  · refine ⟨0,?_⟩
    intro x
    rw [affineMap_two_coordinates F x,h0,h1,h2]
    ext <;> simp [triangleSymmetry]
  · refine ⟨1,?_⟩
    intro x
    rw [affineMap_two_coordinates F x,h0,h1,h2]
    ext <;> simp [triangleSymmetry,swapPoint]
  · refine ⟨2,?_⟩
    intro x
    rw [affineMap_two_coordinates F x,h0,h1,h2]
    ext <;> simp [triangleSymmetry,mirrorPoint] <;> ring
  · refine ⟨3,?_⟩
    intro x
    rw [affineMap_two_coordinates F x,h0,h1,h2]
    ext <;> simp [triangleSymmetry,mirrorPoint,swapPoint] <;> ring
  · refine ⟨4,?_⟩
    intro x
    rw [affineMap_two_coordinates F x,h0,h1,h2]
    ext <;> simp [triangleSymmetry,mirrorPoint,swapPoint] <;> ring
  · refine ⟨5,?_⟩
    intro x
    rw [affineMap_two_coordinates F x,h0,h1,h2]
    ext <;> simp [triangleSymmetry,mirrorPoint,swapPoint] <;> ring

end Equivariant
