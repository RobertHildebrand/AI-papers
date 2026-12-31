import Equivariant.AdditiveDomains
import Equivariant.RelativeInteriorSegments

namespace Equivariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def segmentCarrier (p d : E) : Set E := (fun t : ℝ => p+t • d) '' Set.Icc 0 1

def segmentDomain (p d : E) (J K : Set E) : Set (ℝ × E) :=
  {z | z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ J ∧ p+z.1 • d+z.2 ∈ K}

/-- Three feasible points, one interior in each projection, suffice to
produce an interior point in segment-parameter coordinates. -/
theorem segmentDomain_interior_nonempty (p d : E) (J K : Set E)
    (hJ : Convex ℝ J) (hK : Convex ℝ K)
    (hJi : (interior J).Nonempty) (hKi : (interior K).Nonempty)
    (hv : ValidSets (segmentCarrier p d) J K) :
    (interior (segmentDomain p d J K)).Nonempty := by
  obtain ⟨y₁,hy₁,hz₁⟩ := hv.1 (p+(1/2:ℝ) • d) ⟨1/2,by norm_num,rfl⟩
  obtain ⟨y₂,hy₂⟩ := hJi
  obtain ⟨x₂,⟨t₂,ht₂,rfl⟩,hz₂⟩ := hv.2.1 y₂ (interior_subset hy₂)
  obtain ⟨z₃,hz₃⟩ := hKi
  obtain ⟨x₃,⟨t₃,ht₃,rfl⟩,y₃,hy₃,hz₃eq⟩ := hv.2.2 z₃ (interior_subset hz₃)
  let t : ℝ := (1/3)*((1/2)+t₂+t₃)
  let y : E := (1/3:ℝ) • (y₁+y₂+y₃)
  have ht : t ∈ interior (Set.Icc (0:ℝ) 1) :=
    mean_three_interior (convex_Icc 0 1) (by norm_num) ht₂ ht₃
  have hy : y ∈ interior J := by
    convert mean_three_interior hJ hy₂ hy₁ hy₃ using 1 <;> dsimp [y] <;> module
  have hz : p+t • d+y ∈ interior K := by
    have h := mean_three_interior hK hz₃ hz₁ hz₂
    rw [←hz₃eq] at h
    convert h using 1 <;> dsimp [t,y] <;> module
  let U : Set (ℝ × E) := {z | z.1 ∈ interior (Set.Icc (0:ℝ) 1) ∧
    z.2 ∈ interior J ∧ p+z.1 • d+z.2 ∈ interior K}
  have hopen : IsOpen U :=
    (isOpen_interior.preimage continuous_fst).inter
      ((isOpen_interior.preimage continuous_snd).inter
        (isOpen_interior.preimage (by fun_prop)))
  have hsub : U ⊆ segmentDomain p d J K := fun z hz =>
    ⟨interior_subset hz.1,interior_subset hz.2.1,interior_subset hz.2.2⟩
  exact ⟨(t,y),interior_maximal hsub hopen ⟨ht,hy,hz⟩⟩

def segmentPairMap (p d : E) : (ℝ × E) →ᵃ[ℝ] (E × E) where
  toFun z := (p+z.1 • d,z.2)
  linear :=
    { toFun z := (z.1 • d,z.2)
      map_add' := by intro x y; ext <;> simp [add_smul]
      map_smul' := by intro a x; ext <;> simp [smul_smul] }
  map_vadd' := by intro x v; ext <;> simp [add_smul] <;> abel

lemma segmentPairMap_image (p d : E) (J K : Set E) :
    segmentPairMap p d '' segmentDomain p d J K=additiveDomain (segmentCarrier p d) J K := by
  ext z
  constructor
  · rintro ⟨⟨t,y⟩,ht,rfl⟩
    exact ⟨⟨t,ht.1,rfl⟩,ht.2.1,ht.2.2⟩
  · rintro ⟨⟨t,ht,he⟩,hy,hz⟩
    refine ⟨(t,z.2),⟨ht,hy,?_⟩,?_⟩
    · change p+t • d+z.2 ∈ K
      change p+t • d=z.1 at he
      rwa [he]
    · ext <;> simp [segmentPairMap,he]

/-- Validity and full-dimensional other faces imply the entire required
directional affine-hull condition. No relative-interior premise is left
for the application to check. The second displacement may be arbitrary. -/
theorem segment_domain_affine_flat (p d : E) (J K : Set E)
    (hJ : Convex ℝ J) (hK : Convex ℝ K)
    (hJi : (interior J).Nonempty) (hKi : (interior K).Nonempty)
    (hv : ValidSets (segmentCarrier p d) J K) :
    ∀ z ∈ additiveDomain (segmentCarrier p d) J K,
      ∀ v ∈ Submodule.span ℝ ({d} : Set E), ∀ w : E,
        (z.1+v,z.2+w) ∈ affineSpan ℝ (additiveDomain (segmentCarrier p d) J K) := by
  have hi := segmentDomain_interior_nonempty p d J K hJ hK hJi hKi hv
  have htop : affineSpan ℝ (segmentDomain p d J K)=⊤ :=
    affineSpan_eq_top_of_nonempty_interior
      (hi.mono (interior_mono (subset_convexHull ℝ _)))
  have he : (⊤ : AffineSubspace ℝ (ℝ × E)).map (segmentPairMap p d)=
      affineSpan ℝ (additiveDomain (segmentCarrier p d) J K) := by
    rw [←htop,AffineSubspace.map_span,segmentPairMap_image]
  intro z hz v hv w
  obtain ⟨t,_,ht⟩ := hz.1
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hv
  rw [←he]
  refine ⟨(t+a,z.2+w),by trivial,?_⟩
  apply Prod.ext
  · change p+(t+a) • d=z.1+v
    change p+t • d=z.1 at ht
    rw [add_smul,←ht,←ha]
    abel
  · rfl

end Equivariant
