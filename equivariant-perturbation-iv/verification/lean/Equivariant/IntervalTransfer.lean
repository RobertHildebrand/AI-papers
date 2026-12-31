import Equivariant.IntervalConsequences
import Equivariant.AdditiveDomains

namespace Equivariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Full-dimensional interval rigidity on convex sets, in any explicitly
identified finite-dimensional coordinate space. Only the published interval
lemma is a hypothesis; validity supplies the projection and interior facts. -/
theorem interval_on_convex_sets (interval : ConvexDomainIntervalLemma)
    (k : ℕ) (e : E ≃L[ℝ] Space k) (a b c : E → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (I J K : Set E) (hI : Convex ℝ I) (hJ : Convex ℝ J) (hK : Convex ℝ K)
    (hIi : (interior I).Nonempty) (hJi : (interior J).Nonempty)
    (hKi : (interior K).Nonempty) (hv : ValidSets I J K)
    (hadd : ∀ x ∈ I, ∀ y ∈ J, x+y ∈ K → a x+b y=c (x+y)) :
    ∃ g : E →ₗ[ℝ] ℝ, ∃ α β γ : ℝ,
      (∀ x ∈ I, a x=g x+α) ∧ (∀ y ∈ J, b y=g y+β) ∧
      (∀ z ∈ K, c z=g z+γ) := by
  let I' := e '' I
  let J' := e '' J
  let K' := e '' K
  have hI' : Convex ℝ I' := hI.linear_image e.toLinearMap
  have hJ' : Convex ℝ J' := hJ.linear_image e.toLinearMap
  have hK' : Convex ℝ K' := hK.linear_image e.toLinearMap
  have interior_image (S : Set E) : e '' interior S=interior (e '' S) :=
    e.toHomeomorph.image_interior S
  have hIi' : (interior I').Nonempty := by
    rw [←interior_image]
    exact hIi.image e
  have hJi' : (interior J').Nonempty := by
    rw [←interior_image]
    exact hJi.image e
  have hKi' : (interior K').Nonempty := by
    rw [←interior_image]
    exact hKi.image e
  have hv' : ValidSets I' J' K' := hv.linear_image e.toLinearMap
  let Ω := additiveDomain I' J' K'
  have ha' : Continuous (a ∘ e.symm) := ha.comp e.symm.continuous
  have hb' : Continuous (b ∘ e.symm) := hb.comp e.symm.continuous
  have hc' : Continuous (c ∘ e.symm) := hc.comp e.symm.continuous
  have hadd' : ∀ p ∈ Ω, (a ∘ e.symm) p.1+(b ∘ e.symm) p.2=(c ∘ e.symm) (p.1+p.2) := by
    intro p hp
    obtain ⟨x,hx,hxe⟩ := hp.1
    obtain ⟨y,hy,hye⟩ := hp.2.1
    obtain ⟨z,hz,hze⟩ := hp.2.2
    have hxy : x+y=z := e.injective (by rw [map_add,hxe,hye,hze])
    simp only [Function.comp_apply,←hxe,←hye,←map_add,e.symm_apply_apply]
    exact hadd x hx y hy (hxy ▸ hz)
  obtain ⟨g,⟨α,hα⟩,⟨β,hβ⟩,⟨γ,hγ⟩⟩ := interval_full_dimensional interval k
    (a ∘ e.symm) (b ∘ e.symm) (c ∘ e.symm) Ω ha' hb' hc'
    (additiveDomain_convex hI' hJ' hK') hadd'
    (additiveDomain_interior_nonempty hI' hJ' hK' hIi' hJi' hKi' hv')
  have hp1 : firstProjection Ω=I' := validSets_first hv'
  have hp2 : secondProjection Ω=J' := validSets_second hv'
  have hp3 : sumProjection Ω=K' := validSets_sum hv'
  refine ⟨g.comp e.toLinearMap,α,β,γ,?_,?_,?_⟩
  · intro x hx
    have h := hα (e x) (hp1.symm ▸ (Set.mem_image_of_mem e hx))
    simpa using h
  · intro y hy
    have h := hβ (e y) (hp2.symm ▸ (Set.mem_image_of_mem e hy))
    simpa using h
  · intro z hz
    have h := hγ (e z) (hp3.symm ▸ (Set.mem_image_of_mem e hz))
    simpa using h

end Equivariant
