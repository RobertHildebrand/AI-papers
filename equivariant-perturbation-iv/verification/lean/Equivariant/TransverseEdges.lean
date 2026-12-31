import Equivariant.EdgeTriangleReduction

namespace Equivariant

/-- Each transverse chart used in the reduction is an actual coarse
boundary edge, with only identity/reflection of its unit parameter. -/
theorem triangle_transverse_is_edge (q : ℕ) (i j : ℤ) (b : Bool) (d : EdgeDirection) :
    ∃ k l : ℤ, ∃ e : EdgeDirection, ∃ reverse : Bool, ∀ t : ℝ,
      triangleTransverse q i j b d t=edgePoint q k l e (edgeParameter reverse t) := by
  cases d <;> cases b
  · refine ⟨i,j-1,.vertical,true,?_⟩
    intro t
    ext <;> simp [triangleTransverse,trianglePoint,unitTransverse,orientationSign,
      edgePoint,edgeParameter,edgeVector] <;> ring
  · refine ⟨i,j,.vertical,false,?_⟩
    intro t
    ext <;> simp [triangleTransverse,trianglePoint,unitTransverse,orientationSign,
      edgePoint,edgeParameter,edgeVector] <;> ring
  · refine ⟨i-1,j,.horizontal,true,?_⟩
    intro t
    ext <;> simp [triangleTransverse,trianglePoint,unitTransverse,orientationSign,
      edgePoint,edgeParameter,edgeVector] <;> ring
  · refine ⟨i,j,.horizontal,false,?_⟩
    intro t
    ext <;> simp [triangleTransverse,trianglePoint,unitTransverse,orientationSign,
      edgePoint,edgeParameter,edgeVector] <;> ring
  · refine ⟨i-1,j,.horizontal,true,?_⟩
    intro t
    ext <;> simp [triangleTransverse,trianglePoint,unitTransverse,orientationSign,
      edgePoint,edgeParameter,edgeVector] <;> ring
  · refine ⟨i,j,.horizontal,false,?_⟩
    intro t
    ext <;> simp [triangleTransverse,trianglePoint,unitTransverse,orientationSign,
      edgePoint,edgeParameter,edgeVector] <;> ring

theorem parallel_triangle_zero_of_zero_edges (q : ℕ) (i j : ℤ) (b : Bool)
    (d : EdgeDirection) (u : Point → ℝ)
    (hfiber : ParallelFibers d (triangle q i j b) u)
    (hedge : ∀ k l e x, x ∈ (GridFace.edge k l e).carrier q → u x=0) :
    ∀ x ∈ triangle q i j b, u x=0 := by
  intro x hx
  obtain ⟨t,ht,hxt⟩ := triangle_transverse_covers q i j b d x hx
  have he := hfiber x hx _ (triangleTransverse_mem q i j b d t ht) hxt
  obtain ⟨k,l,e,r,hchart⟩ := triangle_transverse_is_edge q i j b d
  rw [hchart] at he
  exact he.trans (hedge k l e _ (edgePoint_mem q k l e _ (edgeParameter_mem r ht)))

/-- Hence this constrained relation cannot carry a nonzero triangle
interior when every coarse edge trace is zero. -/
theorem edge_triangle_zero_of_zero_edges (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ)
    (d : EdgeDirection) (b₂ b₃ : Bool)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.triangle i₂ j₂ b₂) (.triangle i₃ j₃ b₃)).Valid q)
    (u : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0)
    (hedge : ∀ k l e x, x ∈ (GridFace.edge k l e).carrier q → u x=0)
    (hadd : ∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q,
      ∀ y ∈ triangle q i₂ j₂ b₂, x+y ∈ triangle q i₃ j₃ b₃ → u x+u y=u (x+y)) :
    (∀ x ∈ triangle q i₂ j₂ b₂, u x=0) ∧ (∀ x ∈ triangle q i₃ j₃ b₃, u x=0) := by
  obtain ⟨r,hr⟩ := edge_triangle_relation_iff interval q hq _ _ _ _ _ _ d b₂ b₃ hv u hu hz
  obtain ⟨_,hJ,hK,_⟩ := hr.mp hadd
  exact ⟨parallel_triangle_zero_of_zero_edges q i₂ j₂ b₂ d u hJ hedge,
    parallel_triangle_zero_of_zero_edges q i₃ j₃ b₃ d u hK hedge⟩

end Equivariant
