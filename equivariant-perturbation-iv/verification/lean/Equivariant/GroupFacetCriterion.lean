import Equivariant.GroupProblem

namespace Equivariant

variable {G : Type*} [AddCommGroup G]

/-- Equality in a finite subadditivity bound transfers when every tight
binary additivity equation transfers. This is induction on the integer
vector, represented as a list with repetitions. -/
lemma additive_inclusion_list_equality (π ψ : G → ℝ)
    (hπ0 : π 0=0) (hψ0 : ψ 0=0) (hπ : SubadditiveProfile π)
    (hadd : ∀ x y, π x+π y=π (x+y) → ψ x+ψ y=ψ (x+y)) :
    ∀ xs : List G, groupEvaluation xs π=π xs.sum →
      groupEvaluation xs ψ=ψ xs.sum := by
  intro xs
  induction xs with
  | nil => simp [groupEvaluation_eq_sum,hψ0]
  | cons x xs ih =>
    intro he
    have htail := subadditive_list_bound π hπ0 hπ xs
    have hsub := hπ x xs.sum
    have he' : π x+groupEvaluation xs π=π (x+xs.sum) := by
      simpa [groupEvaluation_eq_sum] using he
    have htight : groupEvaluation xs π=π xs.sum := by linarith
    have hpair : π x+π xs.sum=π (x+xs.sum) := by linarith
    have hψtail := ih htight
    have hψpair := hadd x xs.sum hpair
    simpa [groupEvaluation_eq_sum] using
      (show ψ x+groupEvaluation xs ψ=ψ (x+xs.sum) by rw [hψtail,hψpair])

/-- Additivity inclusion implies inclusion of all tight feasible integer
vectors. No minimality characterization or facet theorem is assumed. -/
theorem additive_inclusion_tight (f : G) (π ψ : G → ℝ)
    (hπ : NormalizedProfile f π) (hψ0 : ψ 0=0) (hψf : ψ f=1)
    (hadd : ∀ x y, π x+π y=π (x+y) → ψ x+ψ y=ψ (x+y)) :
    ∀ xs : List G, xs.sum=f → groupEvaluation xs π=1 → groupEvaluation xs ψ=1 := by
  intro xs hxs htight
  have h := additive_inclusion_list_equality π ψ hπ.1 hψ0 hπ.2.2 hadd xs
    (by rw [hxs,hπ.2.1]; exact htight)
  rwa [hxs,hψf] at h

/-- A valid competitor preserving the tight integer vectors automatically
has normalization, symmetry, and subadditivity. Thus a facet test may
restrict to minimal profiles without assuming a minimal-majorant theorem. -/
theorem tight_competitor_minimalProfile (f : G) (π ψ : G → ℝ)
    (hπ : MinimalProfile f π) (hψ : GroupValid f ψ)
    (htight : ∀ xs : List G, xs.sum=f → groupEvaluation xs π=1 → groupEvaluation xs ψ=1) :
    MinimalProfile f ψ := by
  have hψf : ψ f=1 := by
    have h := htight [f] (by simp) (by simp [groupEvaluation_eq_sum,hπ.1.2.1])
    simpa [groupEvaluation_eq_sum] using h
  have hψ0 : ψ 0=0 := by
    have h := htight [0,f] (by simp) (by simp [groupEvaluation_eq_sum,hπ.1.1,hπ.1.2.1])
    simp only [groupEvaluation_eq_sum,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,hψf] at h
    linarith
  have hsym : SymmetricProfile f ψ := by
    intro x
    have h := htight [x,f-x] (by simp)
      (by simpa [groupEvaluation_eq_sum] using hπ.2 x)
    simpa [groupEvaluation_eq_sum] using h
  refine ⟨⟨hψ0,hψf,?_⟩,hsym⟩
  intro x y
  have hsum : ([x,y,f-(x+y)] : List G).sum=f := by simp; abel
  have h := hψ.2 [x,y,f-(x+y)] hsum
  simp only [groupEvaluation_eq_sum,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero] at h
  linarith [hsym (x+y)]

/-- The facet criterion for the group model, proved directly from the
definitions. The quantified competitors are nonnegative minimal profiles;
there is no additional literature hypothesis. -/
theorem groupFacet_iff_additivity_rigidity (f : G) (π : G → ℝ)
    (hnonneg : ∀ x, 0 ≤ π x) (hπ : MinimalProfile f π) :
    GroupFacet f π ↔
      ∀ ψ : G → ℝ, (∀ x, 0 ≤ ψ x) → MinimalProfile f ψ →
        (∀ x y, π x+π y=π (x+y) → ψ x+ψ y=ψ (x+y)) → ψ=π := by
  constructor
  · intro hf ψ hn hp hadd
    exact hf.2 ψ (minimalProfile_groupMinimal f ψ hn hp).1
      (additive_inclusion_tight f π ψ hπ.1 hp.1.1 hp.1.2.1 hadd)
  · intro hr
    refine ⟨(minimalProfile_groupMinimal f π hnonneg hπ).1,?_⟩
    intro ψ hv htight
    have hp := tight_competitor_minimalProfile f π ψ hπ hv htight
    exact hr ψ hv.1 hp (tight_inclusion_additivity f π ψ hπ.2 hp.2 htight)

/-- Every inequality tight at a valid midpoint is tight at both summands. -/
lemma midpoint_tight_inclusion (f : G) (π a b : G → ℝ)
    (ha : GroupValid f a) (hb : GroupValid f b) (hmid : a+b=π+π) :
    ∀ xs : List G, xs.sum=f → groupEvaluation xs π=1 →
      groupEvaluation xs a=1 ∧ groupEvaluation xs b=1 := by
  intro xs hxs hπxs
  have he := congrArg (groupEvaluation xs) hmid
  rw [map_add,map_add,hπxs] at he
  constructor <;> linarith [ha.2 xs hxs,hb.2 xs hxs]

/-- Minimal profiles are inherited by arbitrary valid midpoint summands.
This follows from tight pairs and triples, without using the published
characterization of all minimal valid functions. -/
theorem valid_midpoint_minimalProfiles (f : G) (π a b : G → ℝ)
    (hπ : MinimalProfile f π) (ha : GroupValid f a) (hb : GroupValid f b)
    (hmid : a+b=π+π) : MinimalProfile f a ∧ MinimalProfile f b := by
  have ht := midpoint_tight_inclusion f π a b ha hb hmid
  exact ⟨tight_competitor_minimalProfile f π a hπ ha (fun xs hs he => (ht xs hs he).1),
    tight_competitor_minimalProfile f π b hπ hb (fun xs hs he => (ht xs hs he).2)⟩

/-- The finite-group kernel criterion among all valid functions, with no
literature premise. Nonnegativity of finite subadditive profiles and the
tight-pair argument discharge both directions of the reduction. -/
theorem finite_group_extreme_iff_kernel [Fintype G] (f : G) (π : G → ℝ)
    (hπ : MinimalProfile f π) :
    MidpointExtreme (GroupValid f) π ↔
      ∀ w : G → ℝ, w 0=0 → w f=0 →
        (∀ x y, π x+π y=π (x+y) → w x+w y=w (x+y)) → w=0 := by
  rw [←finite_minimal_profile_kernel_criterion f π hπ]
  constructor
  · intro he a b ha hb hmid
    exact he a b
      (minimalProfile_groupMinimal f a (finite_subadditive_nonnegative a ha.1.1 ha.1.2.2) ha).1
      (minimalProfile_groupMinimal f b (finite_subadditive_nonnegative b hb.1.1 hb.1.2.2) hb).1 hmid
  · intro he a b ha hb hmid
    have hp := valid_midpoint_minimalProfiles f π a b hπ ha hb hmid
    exact he a b hp.1 hp.2 hmid

/-- In the finite group model, facets and extreme minimal profiles coincide.
The proof reduces the difference of two competitors to the checked kernel. -/
theorem finite_group_facet_iff_extreme [Fintype G] (f : G) (π : G → ℝ)
    (hπ : MinimalProfile f π) :
    GroupFacet f π ↔ MidpointExtreme (GroupValid f) π := by
  refine ⟨groupFacet_extreme f π,?_⟩
  intro he
  apply (groupFacet_iff_additivity_rigidity f π
    (finite_subadditive_nonnegative π hπ.1.1 hπ.1.2.2) hπ).mpr
  intro ψ _ hψ hadd
  have hk := (finite_group_extreme_iff_kernel f π hπ).mp he
  have hw : ψ-π=0 := by
    apply hk (ψ-π)
    · simp [hψ.1.1,hπ.1.1]
    · simp [hψ.1.2.1,hπ.1.2.1]
    · intro x y hxy
      change ψ x-π x+(ψ y-π y)=ψ (x+y)-π (x+y)
      linarith [hadd x y hxy]
  exact sub_eq_zero.mp hw

end Equivariant
