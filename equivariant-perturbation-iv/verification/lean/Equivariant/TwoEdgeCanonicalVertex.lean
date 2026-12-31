import Equivariant.EdgePairChart
import Equivariant.SymmetryInverse

namespace Equivariant

/-- Any valid two-edge equation forces a canonical vertex in the fixed
triangle coordinates. There is no separate chart-compatibility hypothesis. -/
theorem two_edge_profiles_canonical_vertex (q : ℕ) (hq : 0 < q)
    (i j k l a b : ℤ) (d e : EdgeDirection) (hde : d ≠ e) (o : Bool)
    (hv : (FaceTriple.mk (.edge i j d) (.edge k l e) (.triangle a b o)).Valid q)
    (f g u : Point → ℝ) (hf : ∀ x, OnGrid q x → f x=0) (hg : ∀ x, OnGrid q x → g x=0)
    (hadd : ∀ x ∈ (GridFace.edge i j d).carrier q,
      ∀ y ∈ (GridFace.edge k l e).carrier q, x+y ∈ triangle q a b o → f x+g y=u (x+y)) :
    HasCanonicalVertex (u ∘ trianglePoint q a b o) := by
  obtain ⟨r₁,r₂,hdom⟩ := two_edge_parameter_domain q hq i j k l a b d e hde o hv
  obtain ⟨n,hn⟩ := edgePairChart_symmetry q hq i j k l a b d e hde o r₁ r₂ hdom
  let I := fun t => edgePoint q i j d (edgeParameter r₁ t)
  let J := fun t => edgePoint q k l e (edgeParameter r₂ t)
  let U := u ∘ edgePairChart q i j k l d e r₁ r₂
  have hU : ∀ x y, (x,y) ∈ standardTriangle → U (x,y)=1*(f ∘ I) x+1*(g ∘ J) y := by
    intro x y hxy
    have he := hadd (I x) (edgePoint_mem q i j d _ (edgeParameter_mem r₁
      ⟨hxy.1,by linarith [hxy.2.1,hxy.2.2]⟩))
      (J y) (edgePoint_mem q k l e _ (edgeParameter_mem r₂
      ⟨hxy.2.1,by linarith [hxy.1,hxy.2.2]⟩)) ((hdom x y).mpr hxy)
    change u (I x+J y)=1*f (I x)+1*g (J y)
    simpa only [one_mul] using he.symm
  have hI0 : (f ∘ I) 0=0 := hf _ (edgePoint_parameter_endpoint_grid q i j d r₁ 0 (Or.inl rfl))
  have hJ0 : (g ∘ J) 0=0 := hg _ (edgePoint_parameter_endpoint_grid q k l e r₂ 0 (Or.inl rfl))
  have hc := ((two_edge_functional_iff U (f ∘ I) (g ∘ J) 1 1 hI0 hJ0).mp hU).2.2
  have hprofile : (u ∘ trianglePoint q a b o) ∘ triangleSymmetry n=U := by
    funext x
    simp only [U,Function.comp_apply,hn]
  apply HasCanonicalVertex.of_symmetry n
  rw [hprofile]
  exact Or.inl hc

end Equivariant
