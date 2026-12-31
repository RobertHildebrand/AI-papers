import Equivariant.SegmentDomain
import Equivariant.IntervalAllFibers

namespace Equivariant

lemma segmentCarrier_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p d : E) : Convex ℝ (segmentCarrier p d) := by
  rintro x ⟨s,hs,rfl⟩ y ⟨t,ht,rfl⟩ a b ha hb hab
  refine ⟨a*s+b*t,(convex_Icc (0:ℝ) 1) hs ht ha hb hab,?_⟩
  have he : a • p+b • p=p := by rw [←add_smul,hab,one_smul]
  simp only [smul_add,add_smul,mul_smul]
  rw [show a • p+a • (s • d)+(b • p+b • (t • d))=
    (a • p+b • p)+(a • (s • d)+b • (t • d)) by abel,he]

/-- A valid segment--full-face--full-face relation has zero segment
profile and constant parallel fibers. Every geometric premise of the
published interval lemma is derived from convexity, interior, and validity. -/
theorem interval_segment_convex (interval : ConvexDomainIntervalLemma)
    (k : ℕ) (p d : Space k) (J K : Set (Space k))
    (hJ : Convex ℝ J) (hK : Convex ℝ K)
    (hJi : (interior J).Nonempty) (hKi : (interior K).Nonempty)
    (hv : ValidSets (segmentCarrier p d) J K)
    (a b c : Space k → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (ha0 : a p=0) (ha1 : a (p+d)=0)
    (hadd : ∀ x ∈ segmentCarrier p d, ∀ y ∈ J, x+y ∈ K → a x+b y=c (x+y)) :
    (∀ x ∈ segmentCarrier p d, a x=0) ∧
    (∀ x ∈ J, ∀ y ∈ J, x-y ∈ Submodule.span ℝ ({d} : Set (Space k)) → b x=b y) ∧
    (∀ x ∈ K, ∀ y ∈ K, x-y ∈ Submodule.span ℝ ({d} : Set (Space k)) → c x=c y) := by
  let Ω := additiveDomain (segmentCarrier p d) J K
  have hp1 : firstProjection Ω=segmentCarrier p d := validSets_first hv
  have hp2 : secondProjection Ω=J := validSets_second hv
  have hp3 : sumProjection Ω=K := validSets_sum hv
  have hp : p ∈ firstProjection Ω := by rw [hp1]; exact ⟨0,by norm_num,by simp⟩
  have hpd : p+d ∈ firstProjection Ω := by rw [hp1]; exact ⟨1,by norm_num,by simp⟩
  have hline : ∀ x ∈ firstProjection Ω, x-p ∈ Submodule.span ℝ ({d} : Set (Space k)) := by
    rw [hp1]
    rintro x ⟨t,ht,rfl⟩
    have h := (Submodule.span ℝ ({d} : Set (Space k))).smul_mem t
      (Submodule.subset_span (Set.mem_singleton d))
    simpa only [add_sub_cancel_left] using h
  have he := interval_zero_edge_all_fibers interval k a b c Ω ha hb hc
    (additiveDomain_convex (segmentCarrier_convex p d) hJ hK)
    (fun z hz => hadd z.1 hz.1 z.2 hz.2.1 hz.2.2) p d hp hpd hline ha0 ha1
    (fun z hz v hvv w _ => segment_domain_affine_flat p d J K hJ hK hJi hKi hv z hz v hvv w)
  rwa [hp1,hp2,hp3] at he

end Equivariant
