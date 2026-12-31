import Equivariant.GlobalFilteredEdges
import Equivariant.ParallelGridEdges

namespace Equivariant

/-- A relation on three distinct edge directions is a homogeneous
reflected trace identity and is retained by the common linear filter. -/
theorem filtered_distinct_edges (m q : ℕ) (hq : 0 < q) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (i j k l a b : ℤ) (d e f : EdgeDirection)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hv : (FaceTriple.mk (.edge i j d) (.edge k l e) (.edge a b f)).Valid q)
    (u v : Point → ℝ) (H : GlobalFilteredEdges m q s u v)
    (hadd : ∀ x ∈ (GridFace.edge i j d).carrier q, ∀ y ∈ (GridFace.edge k l e).carrier q,
      x+y ∈ (GridFace.edge a b f).carrier q → u x+u y=u (x+y)) :
    ∀ x ∈ (GridFace.edge i j d).carrier q, ∀ y ∈ (GridFace.edge k l e).carrier q,
      x+y ∈ (GridFace.edge a b f).carrier q → v x+v y=v (x+y) := by
  obtain ⟨r₁,r₂,hr⟩ := valid_distinct_edge_parameters q hq i j k l a b d e f hde hdf hef hv
  let A := u ∘ edgePoint q i j d
  let B := u ∘ edgePoint q k l e
  let C := u ∘ edgePoint q a b f
  have hrow : Set.EqOn (A+B ∘ edgeParameter r₁) (C ∘ edgeParameter r₂) (Set.Icc 0 1) := by
    intro t ht
    have hxy := (hr t (edgeParameter r₁ t) (edgeParameter r₂ t)).mpr ⟨rfl,rfl⟩
    have he := hadd _ (edgePoint_mem q i j d t ht) _
      (edgePoint_mem q k l e _ (edgeParameter_mem r₁ ht))
      (by rw [hxy]; exact edgePoint_mem q a b f _ (edgeParameter_mem r₂ ht))
    rw [hxy] at he
    exact he
  have hfilter := traceFilter_congr m s hs _ _ hrow
  rw [map_add,traceFilter_orientation,traceFilter_orientation] at hfilter
  rintro x ⟨t,ht,rfl⟩ y ⟨r,hrange,rfl⟩ hxy
  obtain ⟨z,hz,he⟩ := hxy
  change edgePoint q a b f z=edgePoint q i j d t+edgePoint q k l e r at he
  obtain ⟨h₁,h₂⟩ := (hr t r z).mp he.symm
  change v (edgePoint q i j d t)+v (edgePoint q k l e r)=v (edgePoint q i j d t+edgePoint q k l e r)
  rw [←he,H i j d t ht,H k l e r hrange,H a b f z hz,h₁,h₂]
  exact congrFun hfilter t

theorem filtered_parallel_edges (interval : ConvexDomainIntervalLemma)
    (m q : ℕ) (hq : 0 < q) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (i j k l a b : ℤ) (d : EdgeDirection)
    (hv : (FaceTriple.mk (.edge i j d) (.edge k l d) (.edge a b d)).Valid q)
    (u v : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0)
    (H : GlobalFilteredEdges m q s u v)
    (hadd : ∀ x ∈ (GridFace.edge i j d).carrier q, ∀ y ∈ (GridFace.edge k l d).carrier q,
      x+y ∈ (GridFace.edge a b d).carrier q → u x+u y=u (x+y)) :
    ∀ x ∈ (GridFace.edge i j d).carrier q, ∀ y ∈ (GridFace.edge k l d).carrier q,
      x+y ∈ (GridFace.edge a b d).carrier q → v x+v y=v (x+y) := by
  obtain ⟨hI,hJ,hK⟩ := three_parallel_edges_zero interval q hq i j k l a b d hv u hu hz hadd
  intro x hx y hy hxy
  rw [H.zero_edge hs i j d hI x hx,H.zero_edge hs k l d hJ y hy,H.zero_edge hs a b d hK (x+y) hxy]
  ring

end Equivariant
