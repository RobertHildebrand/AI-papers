import Equivariant.TransportedTent
import Equivariant.TransportUniqueness
import Equivariant.AffineTriangles
import Equivariant.TriangulationGluing

namespace Equivariant

/-- A convenient bundled form of transport consistency. -/
lemma SignedMove.copies_compatible (L : Point ≃ₗ[ℝ] Point) (v : Point)
    (S I J : Set Point) (hS : S=(fun y => v+L y) '' standardTriangle)
    (gi gj g : SignedMove) (hi : gi.apply '' S=I) (hj : gj.apply '' S=J)
    (hij : Set.MapsTo g.apply I J) (u : Point → ℝ) :
    ∀ x ∈ I, gj.copy u (g.apply x)=g.sign*gi.copy u x := by
  apply root_copies_satisfy_edge L v I J gi.sign gj.sign g.sign gi.shift gj.shift g.shift
    gi.sign_cases gj.sign_cases g.sign_cases
  · intro x hx
    rw [←hS] at hx
    rw [←hi]
    exact ⟨x,hx,rfl⟩
  · intro x hx
    rw [←hi] at hx
    obtain ⟨y,hy,he⟩ := hx
    exact ⟨y,hS ▸ hy,he⟩
  · intro x hx
    rw [←hj] at hx
    obtain ⟨y,hy,he⟩ := hx
    exact ⟨y,hS ▸ hy,he⟩
  · exact hij
  · intro x _
    exact gi.copy_apply u x
  · intro x _
    exact gj.copy_apply u x

noncomputable def indexedMove (q : ℕ) (i : TriangleIndex) : SignedMove :=
  triangleMove q i.1.1 i.1.2 i.2

noncomputable def triangleCopy (q m : ℕ) (i : TriangleIndex) : Point → ℝ :=
  (indexedMove q i).copy (baseTent q m)

lemma indexedMove_image (q : ℕ) (i : TriangleIndex) :
    (indexedMove q i).apply '' triangle q 0 0 true=indexedTriangle q i :=
  triangleMove_image q i.1.1 i.1.2 i.2

lemma indexedMove_grid (q : ℕ) (i : TriangleIndex) : OnGrid q (indexedMove q i).shift :=
  ⟨i.1.1,i.1.2,rfl⟩

lemma triangleCopy_piecewiseAffine (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m) (i : TriangleIndex) :
    PiecewiseAffine (m*q) (triangleCopy q m i) := by
  exact piecewiseAffine_signed_copy (by omega) _ (baseTent_piecewiseAffine q m hq hm)
    (indexedMove q i).inverse.shift ((indexedMove q i).grid_inverse_shift (indexedMove_grid q i))
    (indexedMove q i).sign (indexedMove q i).sign_cases

lemma triangleCopy_zero_grid (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (i : TriangleIndex) (x : Point) (hx : OnGrid q x) : triangleCopy q m i x=0 := by
  unfold triangleCopy SignedMove.copy
  rw [baseTent_zero_grid q m hq hm _
    ((indexedMove q i).inverse.grid_apply
      ((indexedMove q i).grid_inverse_shift (indexedMove_grid q i)) hx),mul_zero]

lemma triangleCopy_outside (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (i : TriangleIndex) (x : Point) (hx : x ∉ indexedTriangle q i) : triangleCopy q m i x=0 := by
  have hi : (indexedMove q i).inverse.apply x ∉ triangle q 0 0 true := by
    intro hi
    apply hx
    rw [←indexedMove_image q i]
    exact ⟨(indexedMove q i).inverse.apply x,hi,(indexedMove q i).apply_inverse x⟩
  unfold triangleCopy SignedMove.copy
  rw [baseTent_outside q m hq hm _ hi,mul_zero]

lemma triangleCopy_boundary (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (i : TriangleIndex) : ∀ x ∈ frontier (indexedTriangle q i), triangleCopy q m i x=0 :=
  continuous_zero_frontier _ (triangleCopy_piecewiseAffine q m hq hm i).1 _
    (triangleCopy_outside q m hq hm i)

lemma triangle_copies_identify (q m : ℕ) (hq : 0 < q) (i j : TriangleIndex)
    (g : SignedMove) (hmap : Set.MapsTo g.apply (indexedTriangle q i) (indexedTriangle q j)) :
    ∀ x ∈ indexedTriangle q i, triangleCopy q m j (g.apply x)=g.sign*triangleCopy q m i x := by
  obtain ⟨L,v,hroot⟩ := triangle_affine_presentation q hq 0 0 true
  exact SignedMove.copies_compatible L v _ _ _ hroot (indexedMove q i) (indexedMove q j) g
    (indexedMove_image q i) (indexedMove_image q j) hmap (baseTent q m)

lemma triangle_copies_periodic (q m : ℕ) (hq : 0 < q) (k l : ℤ)
    (i : TriangleIndex) (x : Point) (hx : x ∈ indexedTriangle q i) :
    triangleCopy q m (shiftTriangleIndex q k l i) (x+((k:ℝ),(l:ℝ)))=triangleCopy q m i x := by
  let g : SignedMove := ⟨1,((k:ℝ),(l:ℝ)),Or.inl rfl⟩
  have hmap : Set.MapsTo g.apply (indexedTriangle q i)
      (indexedTriangle q (shiftTriangleIndex q k l i)) := by
    change Set.MapsTo (fun x : Point => (1:ℝ) • x+((k:ℝ),(l:ℝ))) _ _
    simpa only [one_smul] using triangle_integer_translate q hq k l i
  simpa [g,SignedMove.apply] using triangle_copies_identify q m hq i _ g hmap x hx

end Equivariant
