import Equivariant.SegmentInterval

namespace Equivariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma segmentCarrier_linear_image (k : ℕ) (e : E →ₗ[ℝ] Space k) (p d : E) :
    e '' segmentCarrier p d=segmentCarrier (e p) (e d) := by
  ext x
  simp only [segmentCarrier,Set.mem_image]
  constructor
  · rintro ⟨y,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,by simp only [map_add,map_smul]⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨p+t • d,⟨t,ht,rfl⟩,by simp only [map_add,map_smul]⟩

/-- Coordinate-independent segment rigidity, via an explicit continuous
linear identification with the space in the literature statement. -/
theorem interval_segment_sets (interval : ConvexDomainIntervalLemma)
    (k : ℕ) (e : E ≃L[ℝ] Space k) (p d : E) (J K : Set E)
    (hJ : Convex ℝ J) (hK : Convex ℝ K)
    (hJi : (interior J).Nonempty) (hKi : (interior K).Nonempty)
    (hv : ValidSets (segmentCarrier p d) J K)
    (a b c : E → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (ha0 : a p=0) (ha1 : a (p+d)=0)
    (hadd : ∀ x ∈ segmentCarrier p d, ∀ y ∈ J, x+y ∈ K → a x+b y=c (x+y)) :
    (∀ x ∈ segmentCarrier p d, a x=0) ∧
    (∀ x ∈ J, ∀ y ∈ J, x-y ∈ Submodule.span ℝ ({d} : Set E) → b x=b y) ∧
    (∀ x ∈ K, ∀ y ∈ K, x-y ∈ Submodule.span ℝ ({d} : Set E) → c x=c y) := by
  have hseg : e '' segmentCarrier p d=segmentCarrier (e p) (e d) :=
    segmentCarrier_linear_image k e.toLinearMap p d
  have hv' : ValidSets (e '' segmentCarrier p d) (e '' J) (e '' K) := hv.linear_image e.toLinearMap
  have hi (S : Set E) : e '' interior S=interior (e '' S) := e.toHomeomorph.image_interior S
  rw [hseg] at hv'
  have hj : (interior (e '' J)).Nonempty := by
    rw [←hi]
    exact hJi.image e
  have hk : (interior (e '' K)).Nonempty := by
    rw [←hi]
    exact hKi.image e
  have hadd' : ∀ x ∈ segmentCarrier (e p) (e d), ∀ y ∈ e '' J,
      x+y ∈ e '' K → (a ∘ e.symm) x+(b ∘ e.symm) y=(c ∘ e.symm) (x+y) := by
    intro x hx y hy hxy
    rw [←hseg] at hx
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    have hmem : x+y ∈ K := by
      obtain ⟨z,hz,he⟩ := hxy
      have he' : z=x+y := e.injective (by simpa only [map_add] using he)
      simpa only [he'] using hz
    simpa only [Function.comp_apply,←map_add,e.symm_apply_apply] using hadd x hx y hy hmem
  have h := interval_segment_convex interval k (e p) (e d) (e '' J) (e '' K)
    (hJ.linear_image e.toLinearMap) (hK.linear_image e.toLinearMap) hj hk hv'
    (a ∘ e.symm) (b ∘ e.symm) (c ∘ e.symm)
    (ha.comp e.symm.continuous) (hb.comp e.symm.continuous) (hc.comp e.symm.continuous)
    (by simpa using ha0) (by simpa only [Function.comp_apply,←map_add,e.symm_apply_apply] using ha1) hadd'
  have hdir (x y : E) (hxy : x-y ∈ Submodule.span ℝ ({d} : Set E)) :
      e x-e y ∈ Submodule.span ℝ ({e d} : Set (Space k)) := by
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hxy
    exact Submodule.mem_span_singleton.mpr ⟨t,by rw [←map_smul,ht,map_sub]⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hx' : e x ∈ segmentCarrier (e p) (e d) := hseg ▸ Set.mem_image_of_mem e hx
    simpa using h.1 (e x) hx'
  · intro x hx y hy hxy
    simpa using h.2.1 (e x) ⟨x,hx,rfl⟩ (e y) ⟨y,hy,rfl⟩ (hdir x y hxy)
  · intro x hx y hy hxy
    simpa using h.2.2 (e x) ⟨x,hx,rfl⟩ (e y) ⟨y,hy,rfl⟩ (hdir x y hxy)

end Equivariant
