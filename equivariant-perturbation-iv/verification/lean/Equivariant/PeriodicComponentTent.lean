import Equivariant.TriangleCopies
import Equivariant.TriangleIntersections

namespace Equivariant

noncomputable def selectedCopies (q m : ℕ) (C : TriangleIndex → Prop)
    (i : TriangleIndex) : Point → ℝ := by
  classical
  exact if C i then triangleCopy q m i else 0

/-- A nonempty, translation-invariant collection of triangles supports a
periodic refined witness with zero boundary. Every signed triangle
identification preserving that collection is satisfied automatically.
This completes the free-component construction once the reduction identifies
which component has no further interior constraints. -/
theorem periodic_component_tent (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (C : TriangleIndex → Prop) (hC : ∃ i, C i)
    (hperiod : ∀ (k l : ℤ) i, C (shiftTriangleIndex q k l i) ↔ C i) :
    ∃ u : Point → ℝ, PiecewiseAffine (m*q) u ∧ Periodic u ∧
      (∀ x, OnGrid q x → u x=0) ∧
      (∃ z, OnGrid (m*q) z ∧ u z ≠ 0) ∧
      (∀ i, Set.EqOn u (selectedCopies q m C i) (indexedTriangle q i)) ∧
      (∀ i j (g : SignedMove),
        Set.MapsTo g.apply (indexedTriangle q i) (indexedTriangle q j) →
        (C i ↔ C j) → ∀ x ∈ indexedTriangle q i, u (g.apply x)=g.sign*u x) := by
  classical
  let f := selectedCopies q m C
  have hf : ∀ i, PiecewiseAffine (m*q) (f i) := by
    intro i
    by_cases hi : C i
    · simpa only [f,selectedCopies,if_pos hi] using triangleCopy_piecewiseAffine q m hq hm i
    · simp only [f,selectedCopies,if_neg hi]
      refine ⟨continuous_const,?_⟩
      intro a b c
      exact ⟨0,0,0,by simp⟩
  have hboundary : ∀ i x, x ∈ frontier (indexedTriangle q i) → f i x=0 := by
    intro i x hx
    by_cases hi : C i
    · simpa only [f,selectedCopies,if_pos hi] using triangleCopy_boundary q m hq hm i x hx
    · simp [f,selectedCopies,hi]
  have hlocal : ∀ i, PiecewiseAffineOn (m*q) (indexedTriangle q i) (f i) := by
    intro i
    exact ⟨(hf i).1.continuousOn,fun a b c _ => (hf i).2 a b c⟩
  obtain ⟨u,hu,hmatch,_⟩ := refined_triangle_gluing q m hq (by omega) f hlocal
    (zero_boundary_agreement q hq f hboundary)
  have hup : Periodic u := by
    apply triangle_gluing_periodic q hq f u hmatch
    intro k l i x hx
    by_cases hi : C i
    · have hj := (hperiod k l i).mpr hi
      simpa only [f,selectedCopies,if_pos hi,if_pos hj] using triangle_copies_periodic q m hq k l i x hx
    · have hj : ¬C (shiftTriangleIndex q k l i) := fun h => hi ((hperiod k l i).mp h)
      simp [f,selectedCopies,hi,hj]
  have huz : ∀ x, OnGrid q x → u x=0 := by
    intro x hx
    obtain ⟨a,b,c,hcell⟩ := triangle_cover q hq x
    let i : TriangleIndex := ((a,b),c)
    rw [hmatch i hcell]
    by_cases hi : C i
    · simpa only [f,selectedCopies,if_pos hi] using triangleCopy_zero_grid q m hq hm i x hx
    · simp [f,selectedCopies,hi]
  have hnonzero : ∃ z, OnGrid (m*q) z ∧ u z ≠ 0 := by
    obtain ⟨i,hi⟩ := hC
    let z : Point := (1/(m*q:ℝ),1/(m*q:ℝ))
    have hzpeak : baseTent q m z=1 := baseTent_peak q m hq hm
    have hzcell : z ∈ triangle q 0 0 true := by
      by_contra hn
      have he := baseTent_outside q m hq hm z hn
      linarith
    have hzgrid : OnGrid (m*q) z := ⟨1,1,by simp [z,Nat.cast_mul]⟩
    have himage : (indexedMove q i).apply z ∈ indexedTriangle q i := by
      rw [←indexedMove_image q i]
      exact ⟨z,hzcell,rfl⟩
    refine ⟨(indexedMove q i).apply z,
      (indexedMove q i).grid_apply (grid_refine (by omega) (indexedMove_grid q i)) hzgrid,?_⟩
    rw [hmatch i himage]
    simp only [f,selectedCopies,if_pos hi,triangleCopy,SignedMove.copy_apply,hzpeak,mul_one]
    rcases (indexedMove q i).sign_cases with h | h <;> rw [h] <;> norm_num
  refine ⟨u,hu,hup,huz,hnonzero,hmatch,?_⟩
  intro i j g hmap hCij x hx
  rw [hmatch j (hmap hx),hmatch i hx]
  by_cases hi : C i
  · have hj := hCij.mp hi
    simpa only [f,selectedCopies,if_pos hi,if_pos hj] using triangle_copies_identify q m hq i j g hmap x hx
  · have hj : ¬C j := fun h => hi (hCij.mpr h)
    simp [f,selectedCopies,hi,hj]

end Equivariant
