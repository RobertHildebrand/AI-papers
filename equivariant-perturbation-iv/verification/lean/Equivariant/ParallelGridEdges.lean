import Equivariant.ParallelEdgeRelations
import Equivariant.EdgeGeometry

namespace Equivariant

lemma parallel_edge_parameters (q : ℕ) (hq : 0 < q)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d : EdgeDirection)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.edge i₂ j₂ d) (.edge i₃ j₃ d)).Valid q) :
    ∃ δ : ℝ, ∀ s t u : ℝ,
      edgePoint q i₁ j₁ d s+edgePoint q i₂ j₂ d t=edgePoint q i₃ j₃ d u ↔ u=s+t+δ := by
  obtain ⟨y,⟨t₀,ht₀,rfl⟩,u₀,hu₀,he⟩ :=
    hv.1 _ (edgePoint_mem q i₁ j₁ d 0 (by norm_num))
  have hbase := (edge_spatial_coordinates q hq _ _ _ _ _ _ d d d 0 t₀ u₀).mp he.symm
  refine ⟨u₀-t₀,?_⟩
  intro s t u
  rw [edge_spatial_coordinates q hq]
  cases d <;>
    simp only [edgeVector,Prod.ext_iff,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,mul_neg_one,
      zero_mul,zero_add,add_zero] at hbase ⊢
  all_goals
    constructor
    · rintro ⟨h1,h2⟩
      linarith [hbase.1,hbase.2]
    · intro h
      constructor <;> linarith [hbase.1,hbase.2]

/-- Actual parallel coarse-grid edges reduce to the one-dimensional
interval theorem; all projection, parameter, and endpoint conditions are
checked from the original relation and the coarse-grid zeros. -/
theorem three_parallel_edges_zero (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d : EdgeDirection)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.edge i₂ j₂ d) (.edge i₃ j₃ d)).Valid q)
    (u : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q,
      ∀ y ∈ (GridFace.edge i₂ j₂ d).carrier q,
      x+y ∈ (GridFace.edge i₃ j₃ d).carrier q → u x+u y=u (x+y)) :
    (∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q, u x=0) ∧
    (∀ x ∈ (GridFace.edge i₂ j₂ d).carrier q, u x=0) ∧
    (∀ x ∈ (GridFace.edge i₃ j₃ d).carrier q, u x=0) := by
  obtain ⟨δ,hδ⟩ := parallel_edge_parameters q hq _ _ _ _ _ _ d hv
  have hv' : ValidSets (Set.Icc (0:ℝ) 1) (Set.Icc (0:ℝ) 1) (Set.Icc (-δ) (1-δ)) := by
    constructor
    · intro s hs
      obtain ⟨y,⟨t,ht,rfl⟩,r,hr,he⟩ := hv.1 _ (edgePoint_mem q i₁ j₁ d s hs)
      have h := (hδ s t r).mp he.symm
      exact ⟨t,ht,by constructor <;> linarith [hr.1,hr.2]⟩
    constructor
    · intro t ht
      obtain ⟨x,⟨s,hs,rfl⟩,r,hr,he⟩ := hv.2.1 _ (edgePoint_mem q i₂ j₂ d t ht)
      have h := (hδ s t r).mp he.symm
      exact ⟨s,hs,by constructor <;> linarith [hr.1,hr.2]⟩
    · intro z hz'
      have hzm : z+δ ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
      obtain ⟨x,⟨s,hs,rfl⟩,y,⟨t,ht,rfl⟩,he⟩ := hv.2.2 _ (edgePoint_mem q i₃ j₃ d (z+δ) hzm)
      have h := (hδ s t (z+δ)).mp he
      exact ⟨s,hs,t,ht,by linarith⟩
  have hadd' : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      s+t ∈ Set.Icc (-δ) (1-δ) →
      u (edgePoint q i₁ j₁ d s)+u (edgePoint q i₂ j₂ d t)=u (edgePoint q i₃ j₃ d (s+t+δ)) := by
    intro s hs t ht hst
    have he := (hδ s t (s+t+δ)).mpr rfl
    rw [←he]
    apply hadd _ (edgePoint_mem q i₁ j₁ d s hs) _ (edgePoint_mem q i₂ j₂ d t ht)
    rw [he]
    exact edgePoint_mem q i₃ j₃ d _ ⟨by linarith [hst.1],by linarith [hst.2]⟩
  obtain ⟨ha,hb,hc⟩ := parallel_profiles_zero interval
    (u ∘ edgePoint q i₁ j₁ d) (u ∘ edgePoint q i₂ j₂ d) (u ∘ edgePoint q i₃ j₃ d)
    (hu.comp (edgePoint_continuous _ _ _ _)) (hu.comp (edgePoint_continuous _ _ _ _))
    (hu.comp (edgePoint_continuous _ _ _ _)) δ hv' hadd'
    (hz _ (edgePoint_endpoints q i₁ j₁ d).1) (hz _ (edgePoint_endpoints q i₁ j₁ d).2)
    (hz _ (edgePoint_endpoints q i₂ j₂ d).1) (hz _ (edgePoint_endpoints q i₂ j₂ d).2)
    (hz _ (edgePoint_endpoints q i₃ j₃ d).1) (hz _ (edgePoint_endpoints q i₃ j₃ d).2)
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨s,hs,rfl⟩
    exact ha s hs
  · rintro x ⟨s,hs,rfl⟩
    exact hb s hs
  · rintro x ⟨s,hs,rfl⟩
    exact hc s hs

end Equivariant
