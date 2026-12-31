import Equivariant.EdgeTriangleRelations
import Equivariant.TransverseMatching

namespace Equivariant

def ParallelFibers (d : EdgeDirection) (K : Set Point) (u : Point → ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, edgeNormal d x=edgeNormal d y → u x=u y

/-- The full local equivalence for edge--triangle--triangle relations:
zero on the edge, parallel-fiber constancy in both triangles, and one
boundary-trace equation with parameter t or 1-t. The orientation and all
geometric/analytical premises are derived, apart from the explicit
published convex-domain interval lemma. -/
theorem edge_triangle_relation_iff (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ)
    (d : EdgeDirection) (b₂ b₃ : Bool)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.triangle i₂ j₂ b₂) (.triangle i₃ j₃ b₃)).Valid q)
    (u : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0) :
    ∃ reverse : Bool,
      (∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q,
        ∀ y ∈ triangle q i₂ j₂ b₂, x+y ∈ triangle q i₃ j₃ b₃ → u x+u y=u (x+y)) ↔
      ((∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q, u x=0) ∧
       ParallelFibers d (triangle q i₂ j₂ b₂) u ∧
       ParallelFibers d (triangle q i₃ j₃ b₃) u ∧
       ∀ t ∈ Set.Icc (0:ℝ) 1, u (triangleTransverse q i₂ j₂ b₂ d t)=
         u (triangleTransverse q i₃ j₃ b₃ d (edgeParameter reverse t))) := by
  obtain ⟨r,hr⟩ := valid_triangle_transverse_parameters q hq _ _ _ _ _ _ d b₂ b₃ hv
  refine ⟨r,?_⟩
  constructor
  · intro hadd
    obtain ⟨hzero,hJ,hK⟩ := edge_triangle_triangle_fibers interval q hq _ _ _ _ _ _ d b₂ b₃ hv u hu hz hadd
    have hJ' : ParallelFibers d (triangle q i₂ j₂ b₂) u :=
      fun x hx y hy he => hJ x hx y hy ((normal_eq_iff_parallel d x y).mp he)
    have hK' : ParallelFibers d (triangle q i₃ j₃ b₃) u :=
      fun x hx y hy he => hK x hx y hy ((normal_eq_iff_parallel d x y).mp he)
    refine ⟨hzero,hJ',hK',?_⟩
    intro t ht
    let y := triangleTransverse q i₂ j₂ b₂ d t
    let z := triangleTransverse q i₃ j₃ b₃ d (edgeParameter r t)
    have hy : y ∈ triangle q i₂ j₂ b₂ := triangleTransverse_mem q i₂ j₂ b₂ d t ht
    have hz' : z ∈ triangle q i₃ j₃ b₃ := triangleTransverse_mem q i₃ j₃ b₃ d _ (edgeParameter_mem r ht)
    obtain ⟨x,hx,hxy⟩ := hv.2.1 y hy
    have he := hadd x hx y hy hxy
    have hn : edgeNormal d (x+y)=edgeNormal d z := by
      rw [map_add,edge_carrier_normal q i₁ j₁ d x hx]
      exact (hr t (edgeParameter r t)).mpr rfl
    have hval := hK' (x+y) hxy z hz' hn
    linarith [hzero x hx]
  · rintro ⟨hzero,hJ,hK,htrace⟩ x hx y hy hxy
    obtain ⟨t,ht,hyt⟩ := triangle_transverse_covers q i₂ j₂ b₂ d y hy
    have hJt := triangleTransverse_mem q i₂ j₂ b₂ d t ht
    have hKt := triangleTransverse_mem q i₃ j₃ b₃ d (edgeParameter r t) (edgeParameter_mem r ht)
    have hyval := hJ y hy _ hJt hyt
    have hn : edgeNormal d (x+y)=
        edgeNormal d (triangleTransverse q i₃ j₃ b₃ d (edgeParameter r t)) := by
      rw [map_add,edge_carrier_normal q i₁ j₁ d x hx,hyt]
      exact (hr t (edgeParameter r t)).mpr rfl
    have hzval := hK (x+y) hxy _ hKt hn
    linarith [hzero x hx,htrace t ht]

end Equivariant
