import Equivariant.TriangleInteriors
import Equivariant.TriangulationGluing

namespace Equivariant

/-- A point interior to a coarse triangle belongs to no other coarse
triangle, including the other triangles' boundaries. -/
theorem triangle_interior_unique (q : ℕ) (hq : 0 < q)
    (i j k l : ℤ) (b c : Bool) (x : Point)
    (hx : x ∈ interior (triangle q i j b)) (hy : x ∈ triangle q k l c) :
    i=k ∧ j=l ∧ b=c := by
  cases b <;> cases c
  · rw [triangle_interior_negative q hq] at hx
    rw [triangle_negative_iff q hq] at hy
    rcases hx with ⟨hx1,hx2,hx3⟩
    rcases hy with ⟨hy1,hy2,hy3⟩
    have hi := integer_cell_unique (i-1) (k-1) ((q:ℝ)*x.1)
      (by push_cast; nlinarith) (by push_cast; linarith)
      (by push_cast; nlinarith) (by push_cast; linarith)
    have hj := integer_cell_unique (j-1) (l-1) ((q:ℝ)*x.2)
      (by push_cast; nlinarith) (by push_cast; linarith)
      (by push_cast; nlinarith) (by push_cast; linarith)
    exact ⟨by omega,by omega,rfl⟩
  · rw [triangle_interior_negative q hq] at hx
    rw [triangle_positive_iff q hq] at hy
    rcases hx with ⟨hx1,hx2,hx3⟩
    rcases hy with ⟨hy1,hy2,hy3⟩
    have hi := integer_cell_unique (i-1) k ((q:ℝ)*x.1)
      (by push_cast; nlinarith) (by push_cast; linarith) hy1 (by nlinarith)
    have hj := integer_cell_unique (j-1) l ((q:ℝ)*x.2)
      (by push_cast; nlinarith) (by push_cast; linarith) hy2 (by nlinarith)
    have hi' : (i:ℝ)-1=k := by exact_mod_cast hi
    have hj' : (j:ℝ)-1=l := by exact_mod_cast hj
    exfalso
    nlinarith
  · rw [triangle_interior_positive q hq] at hx
    rw [triangle_negative_iff q hq] at hy
    rcases hx with ⟨hx1,hx2,hx3⟩
    rcases hy with ⟨hy1,hy2,hy3⟩
    have hi := integer_cell_unique i (k-1) ((q:ℝ)*x.1) hx1 (by nlinarith)
      (by push_cast; nlinarith) (by push_cast; linarith)
    have hj := integer_cell_unique j (l-1) ((q:ℝ)*x.2) hx2 (by nlinarith)
      (by push_cast; nlinarith) (by push_cast; linarith)
    have hi' : (i:ℝ)=(k:ℝ)-1 := by exact_mod_cast hi
    have hj' : (j:ℝ)=(l:ℝ)-1 := by exact_mod_cast hj
    exfalso
    nlinarith
  · rw [triangle_interior_positive q hq] at hx
    rw [triangle_positive_iff q hq] at hy
    rcases hx with ⟨hx1,hx2,hx3⟩
    rcases hy with ⟨hy1,hy2,hy3⟩
    have hi := integer_cell_unique i k ((q:ℝ)*x.1) hx1 (by nlinarith) hy1 (by nlinarith)
    have hj := integer_cell_unique j l ((q:ℝ)*x.2) hx2 (by nlinarith) hy2 (by nlinarith)
    exact ⟨hi,hj,rfl⟩

/-- Distinct coarse cells meet only on both boundaries. -/
theorem indexedTriangle_intersection_frontier (q : ℕ) (hq : 0 < q)
    (i j : TriangleIndex) (hne : i ≠ j) (x : Point)
    (hi : x ∈ indexedTriangle q i) (hj : x ∈ indexedTriangle q j) :
    x ∈ frontier (indexedTriangle q i) ∧ x ∈ frontier (indexedTriangle q j) := by
  have hnot (i j : TriangleIndex) (hne : i ≠ j)
      (hj : x ∈ indexedTriangle q j) : x ∉ interior (indexedTriangle q i) := by
    intro hx
    have h := triangle_interior_unique q hq i.1.1 i.1.2 j.1.1 j.1.2 i.2 j.2 x hx hj
    apply hne
    exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2
  constructor
  · rw [frontier]
    exact ⟨subset_closure hi,hnot i j hne hj⟩
  · rw [frontier]
    exact ⟨subset_closure hj,hnot j i (Ne.symm hne) hi⟩

/-- Zero boundary values discharge all cross-cell gluing conditions,
regardless of which connected component supplies each cell. -/
theorem zero_boundary_agreement (q : ℕ) (hq : 0 < q)
    (f : TriangleIndex → Point → ℝ)
    (hz : ∀ i x, x ∈ frontier (indexedTriangle q i) → f i x=0) :
    ∀ i j x, x ∈ indexedTriangle q i → x ∈ indexedTriangle q j → f i x=f j x := by
  intro i j x hi hj
  by_cases he : i=j
  · rw [he]
  · have hf := indexedTriangle_intersection_frontier q hq i j he x hi hj
    rw [hz i x hf.1,hz j x hf.2]

end Equivariant
