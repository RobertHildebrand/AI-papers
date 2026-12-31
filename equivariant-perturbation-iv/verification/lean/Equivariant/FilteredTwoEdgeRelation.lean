import Equivariant.EdgePairChart
import Equivariant.GlobalFilteredEdges
import Equivariant.FilteredFunctionalEquation

namespace Equivariant

/-- The full original two-edge--triangle equation survives filtering.
The geometric change of vertex labelling is derived, not supplied as a
separate hypothesis. -/
theorem filtered_two_edge_profiles (m q : ℕ) (hq : 0 < q) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (i j k l a b : ℤ) (d e : EdgeDirection)
    (hde : d ≠ e) (o : Bool)
    (hvalid : (FaceTriple.mk (.edge i j d) (.edge k l e) (.triangle a b o)).Valid q)
    (f g u F G v : Point → ℝ) (hf : ∀ x, OnGrid q x → f x=0)
    (hg : ∀ x, OnGrid q x → g x=0)
    (hadd : ∀ x ∈ (GridFace.edge i j d).carrier q,
      ∀ y ∈ (GridFace.edge k l e).carrier q, x+y ∈ triangle q a b o → f x+g y=u (x+y))
    (hE₁ : GlobalFilteredEdges m q s f F) (hE₂ : GlobalFilteredEdges m q s g G)
    (hFB : FilteredBoundary m s (u ∘ trianglePoint q a b o) (v ∘ trianglePoint q a b o))
    (hP : PreservesCanonical (u ∘ trianglePoint q a b o) (v ∘ trianglePoint q a b o)) :
    ∀ x ∈ (GridFace.edge i j d).carrier q,
      ∀ y ∈ (GridFace.edge k l e).carrier q, x+y ∈ triangle q a b o → F x+G y=v (x+y) := by
  obtain ⟨r₁,r₂,hdom⟩ := two_edge_parameter_domain q hq i j k l a b d e hde o hvalid
  obtain ⟨n,hn⟩ := edgePairChart_symmetry q hq i j k l a b d e hde o r₁ r₂ hdom
  have hprofile (f : Point → ℝ) : (f ∘ trianglePoint q a b o) ∘ triangleSymmetry n=
      f ∘ edgePairChart q i j k l d e r₁ r₂ := by
    funext x
    simp only [Function.comp_apply,hn]
  have hFB' := hFB.symmetry n
  have hP' := hP.symmetry n
  rw [hprofile u,hprofile v] at hFB' hP'
  let I := fun t => edgePoint q i j d (edgeParameter r₁ t)
  let J := fun t => edgePoint q k l e (edgeParameter r₂ t)
  have hU : ∀ x y, (x,y) ∈ standardTriangle →
      (u ∘ edgePairChart q i j k l d e r₁ r₂) (x,y)=(f ∘ I) x+(g ∘ J) y := by
    intro x y hxy
    exact (hadd (I x) (edgePoint_mem q i j d _ (edgeParameter_mem r₁
      ⟨hxy.1,by linarith [hxy.2.1,hxy.2.2]⟩))
      (J y) (edgePoint_mem q k l e _ (edgeParameter_mem r₂
      ⟨hxy.2.1,by linarith [hxy.1,hxy.2.2]⟩)) ((hdom x y).mpr hxy)).symm
  have hI0 : (f ∘ I) 0=0 := hf _ (edgePoint_parameter_endpoint_grid q i j d r₁ 0 (Or.inl rfl))
  have hJ0 : (g ∘ J) 0=0 := hg _ (edgePoint_parameter_endpoint_grid q k l e r₂ 0 (Or.inl rfl))
  have hV := filtered_functional_equation m s hs (u ∘ edgePairChart q i j k l d e r₁ r₂)
    (v ∘ edgePairChart q i j k l d e r₁ r₂) (f ∘ I) (g ∘ J) (F ∘ I) (G ∘ J)
    hI0 hJ0 hU hFB' hP' (fun t ht => hE₁.oriented i j d r₁ t ht)
    (fun t ht => hE₂.oriented k l e r₂ t ht)
  rintro x ⟨t,ht,rfl⟩ y ⟨r,hr,rfl⟩ hxy
  change edgePoint q i j d t+edgePoint q k l e r ∈ triangle q a b o at hxy
  change F (edgePoint q i j d t)+G (edgePoint q k l e r)=v (edgePoint q i j d t+edgePoint q k l e r)
  have hT : (edgeParameter r₁ t,edgeParameter r₂ r) ∈ standardTriangle := by
    apply (hdom _ _).mp
    simpa only [edgeParameter_involution] using hxy
  have he := hV _ _ hT
  change v (I (edgeParameter r₁ t)+J (edgeParameter r₂ r))=
    F (I (edgeParameter r₁ t))+G (J (edgeParameter r₂ r)) at he
  simpa only [I,J,edgeParameter_involution] using he.symm

theorem filtered_two_edge_relation (m q : ℕ) (hq : 0 < q) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (i j k l a b : ℤ) (d e : EdgeDirection)
    (hde : d ≠ e) (o : Bool)
    (hvalid : (FaceTriple.mk (.edge i j d) (.edge k l e) (.triangle a b o)).Valid q)
    (u v : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ (GridFace.edge i j d).carrier q,
      ∀ y ∈ (GridFace.edge k l e).carrier q, x+y ∈ triangle q a b o → u x+u y=u (x+y))
    (hE : GlobalFilteredEdges m q s u v)
    (hFB : FilteredBoundary m s (u ∘ trianglePoint q a b o) (v ∘ trianglePoint q a b o))
    (hP : PreservesCanonical (u ∘ trianglePoint q a b o) (v ∘ trianglePoint q a b o)) :
    ∀ x ∈ (GridFace.edge i j d).carrier q,
      ∀ y ∈ (GridFace.edge k l e).carrier q, x+y ∈ triangle q a b o → v x+v y=v (x+y) :=
  filtered_two_edge_profiles m q hq s hs i j k l a b d e hde o hvalid
    u u u v v v hz hz hadd hE hE hFB hP

end Equivariant
