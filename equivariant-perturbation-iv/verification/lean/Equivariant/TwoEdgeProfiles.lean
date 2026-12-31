import Equivariant.TwoEdgeDomains
import Equivariant.Separability

namespace Equivariant

/-- The three-profile version of the two-edge reduction. This permits
signed argument permutations without assuming global oddness. A valid
two-edge--triangle relation is exactly two boundary trace
identifications and one canonical separability equation. The orientations
are obtained from the actual geometry, rather than assumed as input.
No interval-lemma hypothesis or continuity is needed for this equivalence. -/
theorem two_edge_profiles_canonical (q : ℕ) (hq : 0 < q)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d e : EdgeDirection) (h : d ≠ e) (b : Bool)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.edge i₂ j₂ e) (.triangle i₃ j₃ b)).Valid q)
    (f g v : Point → ℝ) (hf : ∀ x, OnGrid q x → f x=0)
    (hg : ∀ x, OnGrid q x → g x=0) :
    ∃ r₁ r₂ : Bool,
      let I := fun s => edgePoint q i₁ j₁ d (edgeParameter r₁ s)
      let J := fun t => edgePoint q i₂ j₂ e (edgeParameter r₂ t)
      let U := fun x : Point => v (I x.1+J x.2)
      (∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q,
        ∀ y ∈ (GridFace.edge i₂ j₂ e).carrier q,
        x+y ∈ triangle q i₃ j₃ b → f x+g y=v (x+y)) ↔
      ((∀ s ∈ Set.Icc (0:ℝ) 1, U (s,0)=f (I s)) ∧
       (∀ t ∈ Set.Icc (0:ℝ) 1, U (0,t)=g (J t)) ∧ CanonicalAtOrigin U) := by
  obtain ⟨r₁,r₂,hdom⟩ := two_edge_parameter_domain q hq _ _ _ _ _ _ d e h b hv
  refine ⟨r₁,r₂,?_⟩
  dsimp only
  let I := fun s => edgePoint q i₁ j₁ d (edgeParameter r₁ s)
  let J := fun t => edgePoint q i₂ j₂ e (edgeParameter r₂ t)
  let U := fun x : Point => v (I x.1+J x.2)
  have hI0 : f (I 0)=0 := by
    cases r₁
    · simpa [I,edgeParameter] using hf _ (edgePoint_endpoints q i₁ j₁ d).1
    · simpa [I,edgeParameter] using hf _ (edgePoint_endpoints q i₁ j₁ d).2
  have hJ0 : g (J 0)=0 := by
    cases r₂
    · simpa [J,edgeParameter] using hg _ (edgePoint_endpoints q i₂ j₂ e).1
    · simpa [J,edgeParameter] using hg _ (edgePoint_endpoints q i₂ j₂ e).2
  have hequiv :
      (∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q,
        ∀ y ∈ (GridFace.edge i₂ j₂ e).carrier q,
        x+y ∈ triangle q i₃ j₃ b → f x+g y=v (x+y)) ↔
      (∀ s t : ℝ, (s,t) ∈ standardTriangle → U (s,t)=f (I s)+g (J t)) := by
    constructor
    · intro he s t hst
      have hs : s ∈ Set.Icc (0:ℝ) 1 := ⟨hst.1,by linarith [hst.2.1,hst.2.2]⟩
      have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨hst.2.1,by linarith [hst.1,hst.2.2]⟩
      exact (he (I s) (edgePoint_mem _ _ _ _ _ (edgeParameter_mem r₁ hs))
        (J t) (edgePoint_mem _ _ _ _ _ (edgeParameter_mem r₂ ht)) ((hdom s t).mpr hst)).symm
    · intro he x hx y hy hxy
      obtain ⟨s,hs,rfl⟩ := hx
      obtain ⟨t,ht,rfl⟩ := hy
      change edgePoint q i₁ j₁ d s+edgePoint q i₂ j₂ e t ∈ triangle q i₃ j₃ b at hxy
      have hIs : I (edgeParameter r₁ s)=edgePoint q i₁ j₁ d s := by
        simp only [I,edgeParameter_involution]
      have hJt : J (edgeParameter r₂ t)=edgePoint q i₂ j₂ e t := by
        simp only [J,edgeParameter_involution]
      have hst : (edgeParameter r₁ s,edgeParameter r₂ t) ∈ standardTriangle :=
        (hdom _ _).mp (by simpa only [edgeParameter_involution] using hxy)
      have h := he _ _ hst
      dsimp only [U] at h
      rw [hIs,hJt] at h
      exact h.symm
  have hcanonical := two_edge_functional_iff U (f ∘ I) (g ∘ J) 1 1 hI0 hJ0
  simp only [one_mul,Function.comp_apply] at hcanonical
  exact hequiv.trans hcanonical

end Equivariant
