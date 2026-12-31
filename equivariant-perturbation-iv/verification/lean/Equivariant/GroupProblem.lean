import Equivariant.FiniteGroupCriterion

namespace Equivariant

variable {G : Type*} [AddCommGroup G]

/-- A feasible integer vector may be written as a finite list of group
elements, repeating an element according to its multiplicity. Evaluation
is linear in the coefficient function, even when entries repeat. -/
noncomputable def groupEvaluation (xs : List G) : (G → ℝ) →ₗ[ℝ] ℝ :=
  (xs.map fun x => LinearMap.proj x).sum

lemma groupEvaluation_eq_sum (xs : List G) (π : G → ℝ) :
    groupEvaluation xs π=(xs.map π).sum := by
  induction xs with
  | nil => simp [groupEvaluation]
  | cons x xs ih => simpa [groupEvaluation] using congrArg (fun z => π x+z) ih

/-- Validity for the group problem G/{0}, in finite-list notation. -/
def GroupValid (f : G) (π : G → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ ∀ xs : List G, xs.sum=f → 1 ≤ groupEvaluation xs π

def GroupMinimal (f : G) (π : G → ℝ) : Prop :=
  GroupValid f π ∧ ∀ ψ, GroupValid f ψ → (∀ x, ψ x ≤ π x) → ψ=π

def GroupFacet (f : G) (π : G → ℝ) : Prop :=
  GroupValid f π ∧ ∀ ψ, GroupValid f ψ →
    (∀ xs : List G, xs.sum=f → groupEvaluation xs π=1 → groupEvaluation xs ψ=1) → ψ=π

/-- Midpoints preserve validity, directly from the defining inequalities. -/
lemma groupValid_midpoint (f : G) (π a b : G → ℝ)
    (ha : GroupValid f a) (hb : GroupValid f b) (hmid : a+b=π+π) : GroupValid f π := by
  constructor
  · intro x
    have h := congrFun hmid x
    change a x+b x=π x+π x at h
    linarith [ha.1 x,hb.1 x]
  · intro xs hxs
    have h := congrArg (groupEvaluation xs) hmid
    rw [map_add,map_add] at h
    linarith [ha.2 xs hxs,hb.2 xs hxs]

/-- Minimality passes to both valid summands of a midpoint decomposition. -/
theorem groupMinimal_midpoint_components (f : G) (π a b : G → ℝ)
    (hπ : GroupMinimal f π) (ha : GroupValid f a) (hb : GroupValid f b)
    (hmid : a+b=π+π) : GroupMinimal f a ∧ GroupMinimal f b := by
  have one_side (a b : G → ℝ) (ha : GroupValid f a) (hb : GroupValid f b)
      (hmid : a+b=π+π) : GroupMinimal f a := by
    refine ⟨ha,?_⟩
    intro ψ hψ hle
    let ρ : G → ℝ := fun x => (ψ x+b x)/2
    have hρmid : ψ+b=ρ+ρ := by funext x; dsimp [ρ]; ring
    have hρ : GroupValid f ρ := groupValid_midpoint f ρ ψ b hψ hb hρmid
    have hρle : ∀ x, ρ x ≤ π x := by
      intro x
      have h := congrFun hmid x
      change a x+b x=π x+π x at h
      dsimp [ρ]
      linarith [hle x]
    have he := hπ.2 ρ hρ hρle
    funext x
    have he' := congrFun he x
    have hm := congrFun hmid x
    change a x+b x=π x+π x at hm
    change (ψ x+b x)/2=π x at he'
    linarith
  exact ⟨one_side a b ha hb hmid,one_side b a hb ha (by rw [add_comm]; exact hmid)⟩

/-- Facets are extreme: a tight midpoint inequality is tight in each valid
summand. This direction does not require a minimality characterization. -/
theorem groupFacet_extreme (f : G) (π : G → ℝ) (hπ : GroupFacet f π) :
    MidpointExtreme (GroupValid f) π := by
  intro a b ha hb hmid
  have ht : ∀ xs : List G, xs.sum=f → groupEvaluation xs π=1 →
      groupEvaluation xs a=1 ∧ groupEvaluation xs b=1 := by
    intro xs hxs hπx
    have he := congrArg (groupEvaluation xs) hmid
    rw [map_add,map_add,hπx] at he
    constructor <;> linarith [ha.2 xs hxs,hb.2 xs hxs]
  exact ⟨hπ.2 a ha (fun xs hxs hx => (ht xs hxs hx).1),
    hπ.2 b hb (fun xs hxs hx => (ht xs hxs hx).2)⟩

lemma subadditive_list_bound (π : G → ℝ) (h0 : π 0=0) (hπ : SubadditiveProfile π)
    (xs : List G) : π xs.sum ≤ groupEvaluation xs π := by
  rw [groupEvaluation_eq_sum]
  induction xs with
  | nil => simp [h0]
  | cons x xs ih =>
    simp only [List.sum_cons,List.map_cons]
    linarith [hπ x xs.sum]

/-- The sufficient half of the minimality characterization is elementary
and is proved here: subadditivity gives validity, and a tight complementary
pair prevents any coefficient from being decreased. -/
theorem minimalProfile_groupMinimal (f : G) (π : G → ℝ)
    (hnonneg : ∀ x, 0 ≤ π x) (hπ : MinimalProfile f π) : GroupMinimal f π := by
  have hv : GroupValid f π := by
    refine ⟨hnonneg,?_⟩
    intro xs hxs
    have he := subadditive_list_bound π hπ.1.1 hπ.1.2.2 xs
    rw [hxs,hπ.1.2.1] at he
    exact he
  refine ⟨hv,?_⟩
  intro ψ hψ hle
  funext x
  have hsum : ([x,f-x] : List G).sum=f := by simp
  have he := hψ.2 [x,f-x] hsum
  rw [groupEvaluation_eq_sum] at he
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
  linarith [hle x,hle (f-x),hπ.2 x]

/-- Tight feasible triples recover every tight additivity equation.
Repeated arguments are handled automatically by the list representation. -/
theorem tight_inclusion_additivity (f : G) (π ψ : G → ℝ)
    (hπ : SymmetricProfile f π) (hψ : SymmetricProfile f ψ)
    (htight : ∀ xs : List G, xs.sum=f → groupEvaluation xs π=1 → groupEvaluation xs ψ=1) :
    ∀ x y, π x+π y=π (x+y) → ψ x+ψ y=ψ (x+y) := by
  intro x y hxy
  have hsum : ([x,y,f-(x+y)] : List G).sum=f := by simp; abel
  have hπxs : groupEvaluation [x,y,f-(x+y)] π=1 := by
    rw [groupEvaluation_eq_sum]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    linarith [hπ (x+y)]
  have he := htight _ hsum hπxs
  rw [groupEvaluation_eq_sum] at he
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
  linarith [hψ (x+y)]

/-- Published Gomory--Johnson characterization, isolated as an explicit
proposition for the chosen quotient group. This declaration is NOT an axiom.
The nonnegative hypothesis is included, as in the paper's formulation. -/
def GroupMinimalityCharacterization (G : Type*) [AddCommGroup G] : Prop :=
  ∀ f : G, f ≠ 0 → ∀ π : G → ℝ,
    GroupMinimal f π ↔ (∀ x, 0 ≤ π x) ∧ MinimalProfile f π

/-- Conditional only on the published minimality characterization, the
finite perturbation criterion holds for extremality among ALL valid functions,
not just among normalized or minimal profiles. -/
theorem finite_group_perturbation_criterion [Fintype G]
    (minimality : GroupMinimalityCharacterization G) (f : G) (hf : f ≠ 0)
    (π : G → ℝ) (hπ : GroupMinimal f π) :
    MidpointExtreme (GroupValid f) π ↔
      ∀ w : G → ℝ, w 0=0 → w f=0 →
        (∀ x y, π x+π y=π (x+y) → w x+w y=w (x+y)) → w=0 := by
  have hp := ((minimality f hf π).mp hπ).2
  rw [←finite_minimal_profile_kernel_criterion f π hp]
  constructor
  · intro he a b ha hb hmid
    have ha' : GroupMinimal f a := (minimality f hf a).mpr
      ⟨finite_subadditive_nonnegative a ha.1.1 ha.1.2.2,ha⟩
    have hb' : GroupMinimal f b := (minimality f hf b).mpr
      ⟨finite_subadditive_nonnegative b hb.1.1 hb.1.2.2,hb⟩
    exact he a b ha'.1 hb'.1 hmid
  · intro he a b ha hb hmid
    have hs := groupMinimal_midpoint_components f π a b hπ ha hb hmid
    exact he a b ((minimality f hf a).mp hs.1).2 ((minimality f hf b).mp hs.2).2 hmid

end Equivariant
