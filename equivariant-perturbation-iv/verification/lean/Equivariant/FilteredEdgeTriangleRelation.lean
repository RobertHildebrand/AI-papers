import Equivariant.FilteredFibers
import Equivariant.GlobalFilteredEdges
import Equivariant.EdgeTriangleProfileReduction

namespace Equivariant

/-- The complete edge--triangle--triangle relation survives reconstruction.
Only the original reduction uses the published interval lemma; the new
function need not be passed through that analytical result again. -/
theorem filtered_edge_triangle_profiles (interval : ConvexDomainIntervalLemma)
    (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d : EdgeDirection) (b₂ b₃ : Bool)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.triangle i₂ j₂ b₂) (.triangle i₃ j₃ b₃)).Valid q)
    (f g u F G v : Point → ℝ) (hf : Continuous f) (hg : Continuous g) (hu : Continuous u)
    (hfz : ∀ x, OnGrid q x → f x=0) (hgz : ∀ x, OnGrid q x → g x=0)
    (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q,
      ∀ y ∈ triangle q i₂ j₂ b₂, x+y ∈ triangle q i₃ j₃ b₃ → f x+g y=u (x+y))
    (hE : GlobalFilteredEdges m q s f F)
    (hFB₂ : FilteredBoundary m s (g ∘ trianglePoint q i₂ j₂ b₂) (G ∘ trianglePoint q i₂ j₂ b₂))
    (hFB₃ : FilteredBoundary m s (u ∘ trianglePoint q i₃ j₃ b₃) (v ∘ trianglePoint q i₃ j₃ b₃))
    (hP₂ : PreservesCanonical (g ∘ trianglePoint q i₂ j₂ b₂) (G ∘ trianglePoint q i₂ j₂ b₂))
    (hP₃ : PreservesCanonical (u ∘ trianglePoint q i₃ j₃ b₃) (v ∘ trianglePoint q i₃ j₃ b₃)) :
    ∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q,
      ∀ y ∈ triangle q i₂ j₂ b₂, x+y ∈ triangle q i₃ j₃ b₃ → F x+G y=v (x+y) := by
  obtain ⟨_,hiff⟩ := edge_triangle_profiles_iff interval q hq _ _ _ _ _ _ d b₂ b₃ hv f g u hf hg hu hfz
  obtain ⟨hzero,hJ,hK,_⟩ := hiff.mp hadd
  obtain ⟨r,hr⟩ := valid_triangle_transverse_parameters q hq _ _ _ _ _ _ d b₂ b₃ hv
  have htrace : Set.EqOn (g ∘ triangleTransverse q i₂ j₂ b₂ d)
      ((u ∘ triangleTransverse q i₃ j₃ b₃ d) ∘ edgeParameter r) (Set.Icc 0 1) := by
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
    have hval := hK (x+y) hxy z hz' hn
    change g y=u z
    linarith [hzero x hx]
  have htraceV : ∀ t ∈ Set.Icc (0:ℝ) 1, G (triangleTransverse q i₂ j₂ b₂ d t)=
      v (triangleTransverse q i₃ j₃ b₃ d (edgeParameter r t)) := by
    intro t ht
    rw [hFB₂.transverse d t ht,hFB₃.transverse d _ (edgeParameter_mem r ht)]
    have he := traceFilter_congr m s hs _ _ htrace
    rw [traceFilter_orientation] at he
    exact congrFun he t
  have hzeroV := hE.zero_edge hs i₁ j₁ d hzero
  have hJV := filtered_grid_parallel_fibers m q hm hq s hs i₂ j₂ b₂ g G hgz hFB₂ hP₂ d hJ
  have hKV := filtered_grid_parallel_fibers m q hm hq s hs i₃ j₃ b₃ u v hz hFB₃ hP₃ d hK
  intro x hx y hy hxy
  obtain ⟨t,ht,hyt⟩ := triangle_transverse_covers q i₂ j₂ b₂ d y hy
  have hJt := triangleTransverse_mem q i₂ j₂ b₂ d t ht
  have hKt := triangleTransverse_mem q i₃ j₃ b₃ d (edgeParameter r t) (edgeParameter_mem r ht)
  have hyval := hJV y hy _ hJt hyt
  have hn : edgeNormal d (x+y)=edgeNormal d (triangleTransverse q i₃ j₃ b₃ d (edgeParameter r t)) := by
    rw [map_add,edge_carrier_normal q i₁ j₁ d x hx,hyt]
    exact (hr t (edgeParameter r t)).mpr rfl
  have hzval := hKV (x+y) hxy _ hKt hn
  linarith [hzeroV x hx,htraceV t ht]

theorem filtered_edge_triangle_relation (interval : ConvexDomainIntervalLemma)
    (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d : EdgeDirection) (b₂ b₃ : Bool)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.triangle i₂ j₂ b₂) (.triangle i₃ j₃ b₃)).Valid q)
    (u v : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q,
      ∀ y ∈ triangle q i₂ j₂ b₂, x+y ∈ triangle q i₃ j₃ b₃ → u x+u y=u (x+y))
    (hE : GlobalFilteredEdges m q s u v)
    (hFB₂ : FilteredBoundary m s (u ∘ trianglePoint q i₂ j₂ b₂) (v ∘ trianglePoint q i₂ j₂ b₂))
    (hFB₃ : FilteredBoundary m s (u ∘ trianglePoint q i₃ j₃ b₃) (v ∘ trianglePoint q i₃ j₃ b₃))
    (hP₂ : PreservesCanonical (u ∘ trianglePoint q i₂ j₂ b₂) (v ∘ trianglePoint q i₂ j₂ b₂))
    (hP₃ : PreservesCanonical (u ∘ trianglePoint q i₃ j₃ b₃) (v ∘ trianglePoint q i₃ j₃ b₃)) :
    ∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q,
      ∀ y ∈ triangle q i₂ j₂ b₂, x+y ∈ triangle q i₃ j₃ b₃ → v x+v y=v (x+y) :=
  filtered_edge_triangle_profiles interval m q hm hq s hs i₁ j₁ i₂ j₂ i₃ j₃ d b₂ b₃ hv
    u u u v v v hu hu hu hz hz hz hadd hE hFB₂ hFB₃ hP₂ hP₃

end Equivariant
