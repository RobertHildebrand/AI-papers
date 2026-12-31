import Mathlib

namespace Equivariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Feasible pairs for an original additive face relation. -/
def additiveDomain (I J K : Set E) : Set (E × E) :=
  {p | p.1 ∈ I ∧ p.2 ∈ J ∧ p.1+p.2 ∈ K}

/-- Surjectivity of all three coordinate projections, independent of meshes. -/
def ValidSets (I J K : Set E) : Prop :=
  (∀ x ∈ I, ∃ y ∈ J, x+y ∈ K) ∧
  (∀ y ∈ J, ∃ x ∈ I, x+y ∈ K) ∧
  (∀ z ∈ K, ∃ x ∈ I, ∃ y ∈ J, x+y=z)

lemma validSets_first {I J K : Set E} (hv : ValidSets I J K) :
    Prod.fst '' additiveDomain I J K=I := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp.1
  · intro hx
    obtain ⟨y,hy,hxy⟩ := hv.1 x hx
    exact ⟨(x,y),⟨hx,hy,hxy⟩,rfl⟩

lemma validSets_second {I J K : Set E} (hv : ValidSets I J K) :
    Prod.snd '' additiveDomain I J K=J := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp.2.1
  · intro hy
    obtain ⟨x,hx,hxy⟩ := hv.2.1 y hy
    exact ⟨(x,y),⟨hx,hy,hxy⟩,rfl⟩

lemma validSets_sum {I J K : Set E} (hv : ValidSets I J K) :
    (fun p : E × E => p.1+p.2) '' additiveDomain I J K=K := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp.2.2
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hv.2.2 z hz
    exact ⟨(x,y),⟨hx,hy,hz⟩,rfl⟩

lemma ValidSets.linear_image {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I J K : Set E} (hv : ValidSets I J K) (e : E →ₗ[ℝ] F) :
    ValidSets (e '' I) (e '' J) (e '' K) := by
  constructor
  · rintro x ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := hv.1 x hx
    exact ⟨e y,⟨y,hy,rfl⟩,⟨x+y,hxy,map_add e x y⟩⟩
  constructor
  · rintro y ⟨y,hy,rfl⟩
    obtain ⟨x,hx,hxy⟩ := hv.2.1 y hy
    exact ⟨e x,⟨x,hx,rfl⟩,⟨x+y,hxy,map_add e x y⟩⟩
  · rintro z ⟨z,hz,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := hv.2.2 z hz
    exact ⟨e x,⟨x,hx,rfl⟩,e y,⟨y,hy,rfl⟩,(map_add e x y).symm⟩

lemma additiveDomain_convex {I J K : Set E}
    (hI : Convex ℝ I) (hJ : Convex ℝ J) (hK : Convex ℝ K) :
    Convex ℝ (additiveDomain I J K) := by
  intro p hp r hr a b ha hb hab
  refine ⟨hI hp.1 hr.1 ha hb hab,hJ hp.2.1 hr.2.1 ha hb hab,?_⟩
  have h := hK hp.2.2 hr.2.2 ha hb hab
  convert h using 1 <;> dsimp <;> module

lemma mean_three_interior {S : Set E} (hS : Convex ℝ S) {x y z : E}
    (hx : x ∈ interior S) (hy : y ∈ S) (hz : z ∈ S) :
    (1/3:ℝ) • (x+y+z) ∈ interior S := by
  have hmid : (1/2:ℝ) • y+(1/2:ℝ) • z ∈ S :=
    hS hy hz (by norm_num) (by norm_num) (by norm_num)
  have h := hS.combo_interior_self_mem_interior hx hmid
    (show (0:ℝ)<1/3 by norm_num) (show (0:ℝ)≤2/3 by norm_num)
    (show (1/3:ℝ)+2/3=1 by norm_num)
  convert h using 1 <;> module

/-- Averaging three feasible pairs gives a pair whose three projections
are all interior, provided each projected set has nonempty interior.
This proves the simultaneous-interior argument without a relative-interior
image theorem or any additional literature assumption. -/
theorem simultaneous_interior {I J K : Set E}
    (hI : Convex ℝ I) (hJ : Convex ℝ J) (hK : Convex ℝ K)
    (hIi : (interior I).Nonempty) (hJi : (interior J).Nonempty)
    (hKi : (interior K).Nonempty) (hv : ValidSets I J K) :
    ∃ x ∈ interior I, ∃ y ∈ interior J, x+y ∈ interior K := by
  obtain ⟨x₁,hx₁⟩ := hIi
  obtain ⟨y₁,hy₁,hz₁⟩ := hv.1 x₁ (interior_subset hx₁)
  obtain ⟨y₂,hy₂⟩ := hJi
  obtain ⟨x₂,hx₂,hz₂⟩ := hv.2.1 y₂ (interior_subset hy₂)
  obtain ⟨z₃,hz₃⟩ := hKi
  obtain ⟨x₃,hx₃,y₃,hy₃,hxy₃⟩ := hv.2.2 z₃ (interior_subset hz₃)
  refine ⟨(1/3:ℝ) • (x₁+x₂+x₃),mean_three_interior hI hx₁ hx₂ hx₃,
    (1/3:ℝ) • (y₁+y₂+y₃),?_,?_⟩
  · convert mean_three_interior hJ hy₂ hy₁ hy₃ using 1 <;> module
  · have h := mean_three_interior hK hz₃ hz₁ hz₂
    rw [←hxy₃] at h
    convert h using 1 <;> module

/-- Consequently, a valid relation among full-dimensional convex faces
has a full-dimensional feasible-pair domain. This discharges the topological
premise of the full-dimensional interval lemma. -/
theorem additiveDomain_interior_nonempty {I J K : Set E}
    (hI : Convex ℝ I) (hJ : Convex ℝ J) (hK : Convex ℝ K)
    (hIi : (interior I).Nonempty) (hJi : (interior J).Nonempty)
    (hKi : (interior K).Nonempty) (hv : ValidSets I J K) :
    (interior (additiveDomain I J K)).Nonempty := by
  obtain ⟨x,hx,y,hy,hxy⟩ := simultaneous_interior hI hJ hK hIi hJi hKi hv
  let U : Set (E × E) := {p | p.1 ∈ interior I ∧ p.2 ∈ interior J ∧ p.1+p.2 ∈ interior K}
  have hopen : IsOpen U :=
    (isOpen_interior.preimage continuous_fst).inter
      ((isOpen_interior.preimage continuous_snd).inter
        (isOpen_interior.preimage (continuous_fst.add continuous_snd)))
  have hsub : U ⊆ additiveDomain I J K := by
    intro p hp
    exact ⟨interior_subset hp.1,interior_subset hp.2.1,interior_subset hp.2.2⟩
  exact ⟨(x,y),interior_maximal hsub hopen ⟨hx,hy,hxy⟩⟩

end Equivariant
