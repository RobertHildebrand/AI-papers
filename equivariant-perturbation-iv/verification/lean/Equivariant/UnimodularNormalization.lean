import Equivariant.CornerNormalization

namespace Equivariant

def integerPoint (p : ℤ × ℤ) : Point := ((p.1:ℝ),(p.2:ℝ))

/-- An integer affine triangle contained in the unit parallelogram of a
unimodular basis has exactly the normalized triangular parameter domain,
after reversing whichever edge parameters are necessary. -/
theorem unimodular_triangle_normalization
    (a b p : ℤ × ℤ)
    (hdet : a.1*b.2-a.2*b.1=1 ∨ a.1*b.2-a.2*b.1= -1)
    (F K : Point ≃ᵃ[ℝ] Point)
    (hF : ∀ x, F x=integerPoint p+x.1 • integerPoint a+x.2 • integerPoint b)
    (hvertices : ∀ v ∈ ({(0,0),(1,0),(0,1)} : Set Point), ∃ z : ℤ × ℤ, K v=integerPoint z)
    (hbox : ∀ z ∈ K '' standardTriangle, ∃ s ∈ Set.Icc (0:ℝ) 1,
      ∃ t ∈ Set.Icc (0:ℝ) 1, F (s,t)=z) :
    ∃ missing : SquareCorner,
      squareFlip missing '' (F.symm '' (K '' standardTriangle))=standardTriangle := by
  let G := K.trans F.symm
  have hcorner : ∀ v ∈ ({(0,0),(1,0),(0,1)} : Set Point),
      ((G v).1=0 ∨ (G v).1=1) ∧ ((G v).2=0 ∨ (G v).2=1) := by
    intro v hv
    obtain ⟨z,hz⟩ := hvertices v hv
    have hvT : v ∈ standardTriangle := by
      rcases hv with rfl | rfl | rfl <;> norm_num [standardTriangle]
    obtain ⟨s,hs,t,ht,hst⟩ := hbox (K v) ⟨v,hvT,rfl⟩
    have hG : G v=(s,t) := by
      change F.symm (K v)=(s,t)
      rw [←hst,F.symm_apply_apply]
    have he := hF (s,t)
    rw [hst,hz] at he
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    dsimp [integerPoint] at he1 he2
    rw [hG]
    exact unimodular_square_corners a b p z s t hdet he1 he2 hs ht
  have hdistinct1 : G (0,0) ≠ G (1,0) := by
    intro h
    have he := G.injective h
    norm_num at he
  have hdistinct2 : G (0,0) ≠ G (0,1) := by
    intro h
    have he := G.injective h
    norm_num at he
  have hdistinct3 : G (1,0) ≠ G (0,1) := by
    intro h
    have he := G.injective h
    norm_num at he
  obtain ⟨missing,hm⟩ := integer_square_triangle_normalizes
    (G (0,0)) (G (1,0)) (G (0,1)) hdistinct1 hdistinct2 hdistinct3
    (hcorner _ (by simp)) (hcorner _ (by simp)) (hcorner _ (by simp))
  refine ⟨missing,?_⟩
  have hGimage : F.symm '' (K '' standardTriangle)=G '' standardTriangle := by
    rw [Set.image_image]
    rfl
  have hHull : G '' standardTriangle=convexHull ℝ ({G (0,0),G (1,0),G (0,1)} : Set Point) :=
    affine_triangle_hull G.toAffineMap
  rw [hGimage,hHull]
  exact hm

end Equivariant
