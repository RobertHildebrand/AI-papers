import Equivariant.EdgePairChart
import Equivariant.CanonicalScaling
import Equivariant.SymmetryInverse

namespace Equivariant

noncomputable def trianglePointAffine (q : ℕ) (i j : ℤ) (b : Bool) : Point →ᵃ[ℝ] Point where
  toFun := trianglePoint q i j b
  linear := (orientationSign b/(q:ℝ)) • LinearMap.id
  map_vadd' := by intro x y; ext <;> simp [trianglePoint] <;> ring

noncomputable def SignedMove.affine (g : SignedMove) : Point →ᵃ[ℝ] Point where
  toFun := g.apply
  linear := g.sign • LinearMap.id
  map_vadd' := by intro x y; ext <;> simp [SignedMove.apply] <;> ring

/-- A signed grid identification between triangles changes normalized
coordinates only by a vertex permutation. -/
theorem signed_triangle_chart (q : ℕ) (hq : 0 < q) (i j k l : ℤ) (b c : Bool)
    (g : SignedMove) (hg : OnGrid q g.shift)
    (hmap : Set.MapsTo g.apply (triangle q i j b) (triangle q k l c)) :
    ∃ n : Fin 6, ∀ x, g.apply (trianglePoint q i j b x)=trianglePoint q k l c (triangleSymmetry n x) := by
  let A := (triangleCoordinatesAffine q k l c).comp (g.affine.comp (trianglePointAffine q i j b))
  have hinj : Function.Injective A := by
    intro x y he
    have he' := congrArg (fun z => triangleCoordinates q i j b (g.inverse.apply (trianglePoint q k l c z))) he
    change triangleCoordinates q i j b (g.inverse.apply (trianglePoint q k l c
      (triangleCoordinates q k l c (g.apply (trianglePoint q i j b x)))))=
      triangleCoordinates q i j b (g.inverse.apply (trianglePoint q k l c
      (triangleCoordinates q k l c (g.apply (trianglePoint q i j b y))))) at he'
    simpa only [trianglePoint_coordinates q hq,g.inverse_apply,triangleCoordinates_point q hq] using he'
  have hv : ∀ x ∈ ({(0,0),(1,0),(0,1)} : Set Point), OnGrid 1 (A x) ∧ A x ∈ standardTriangle := by
    intro x hx
    have hxT : x ∈ standardTriangle := by rcases hx with rfl | rfl | rfl <;> norm_num [standardTriangle]
    have hxG : OnGrid 1 x := by
      rcases hx with rfl | rfl | rfl
      · exact ⟨0,0,by simp⟩
      · exact ⟨1,0,by simp⟩
      · exact ⟨0,1,by simp⟩
    exact ⟨triangleCoordinates_grid q hq k l c (g.grid_apply hg (trianglePoint_unit_grid q i j b hxG)),
      triangleCoordinates_mem q hq k l c (hmap (trianglePoint_mem q i j b x hxT))⟩
  obtain ⟨n,hn⟩ := affine_triangle_symmetry A hinj hv
  refine ⟨n,?_⟩
  intro x
  have he := congrArg (trianglePoint q k l c) (hn x)
  change trianglePoint q k l c (triangleCoordinates q k l c (g.apply (trianglePoint q i j b x)))=_ at he
  simpa only [trianglePoint_coordinates q hq] using he

lemma HasCanonicalVertex.congr {u v : Point → ℝ} (h : HasCanonicalVertex u)
    (he : Set.EqOn u v standardTriangle) : HasCanonicalVertex v := by
  rcases h with h | h | h
  · exact Or.inl ((canonical_origin_congr he).mp h)
  · exact Or.inr (Or.inl ((canonical_right_congr he).mp h))
  · exact Or.inr (Or.inr ((canonical_top_congr he).mp h))

lemma HasCanonicalVertex.mul {u : Point → ℝ} (h : HasCanonicalVertex u) (c : ℝ) (hc : c ≠ 0) :
    HasCanonicalVertex (fun x => c*u x) := by
  rcases h with h | h | h
  · exact Or.inl ((canonical_origin_mul_iff c hc u).mpr h)
  · exact Or.inr (Or.inl ((canonical_right_mul_iff c hc u).mpr h))
  · exact Or.inr (Or.inr ((canonical_top_mul_iff c hc u).mpr h))

/-- Canonical availability propagates along every signed triangle
identification, using only the original functional relation. -/
theorem canonical_vertex_signed_transport (q : ℕ) (hq : 0 < q) (i j k l : ℤ) (b c : Bool)
    (g : SignedMove) (hg : OnGrid q g.shift)
    (hmap : Set.MapsTo g.apply (triangle q i j b) (triangle q k l c))
    (u : Point → ℝ) (he : ∀ x ∈ triangle q i j b, u (g.apply x)=g.sign*u x)
    (hc : HasCanonicalVertex (u ∘ trianglePoint q i j b)) :
    HasCanonicalVertex (u ∘ trianglePoint q k l c) := by
  obtain ⟨n,hn⟩ := signed_triangle_chart q hq i j k l b c g hg hmap
  have hsign : g.sign ≠ 0 := by rcases g.sign_cases with h | h <;> rw [h] <;> norm_num
  apply HasCanonicalVertex.of_symmetry n
  apply (hc.mul g.sign hsign).congr
  intro x hx
  change g.sign*u (trianglePoint q i j b x)=u (trianglePoint q k l c (triangleSymmetry n x))
  rw [←hn,he _ (trianglePoint_mem q i j b x hx)]

end Equivariant
