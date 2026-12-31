import Equivariant.FiniteGridQuotient

namespace Equivariant

lemma minimalProfile_comp {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) (f : G) (π : H → ℝ) (hπ : MinimalProfile (φ f) π) :
    MinimalProfile f (π ∘ φ) := by
  refine ⟨⟨?_,hπ.1.2.1,?_⟩,?_⟩
  · simpa only [Function.comp_apply,map_zero] using hπ.1.1
  · intro x y
    simpa only [Function.comp_apply,map_add] using hπ.1.2.2 (φ x) (φ y)
  · intro x
    simpa only [Function.comp_apply,map_sub] using hπ.2 (φ x)

def gridElement (q : ℕ) (x : Point) (hx : OnGrid q x) : gridTorus q :=
  ⟨torusProjection x,x,hx,rfl⟩

lemma periodic_additivity_descends (π : PlaneTorus → ℝ) (u : Point → ℝ)
    (hu : Periodic u)
    (hadd : ∀ x y, π (torusProjection x)+π (torusProjection y)=π (torusProjection (x+y)) →
      u x+u y=u (x+y)) :
    ∀ x y : PlaneTorus, π x+π y=π (x+y) →
      torusProfile u x+torusProfile u y=torusProfile u (x+y) := by
  intro x y hxy
  obtain ⟨a,rfl⟩ := torusProjection_surjective x
  obtain ⟨b,rfl⟩ := torusProjection_surjective y
  rw [←map_add] at hxy ⊢
  simp only [torusProfile_pullback u hu]
  exact hadd a b hxy

/-- Finite extremality forces any periodic homogeneous additivity
solution, normalized at zero and f, to vanish on the sampling grid. -/
theorem finite_extreme_grid_zero (r : ℕ) (hr : 0 < r) (f : Point) (hf : OnGrid r f)
    (π : PlaneTorus → ℝ) (hπ : MinimalProfile (torusProjection f) π)
    (hext : MidpointExtreme (GroupValid (gridElement r f hf))
      (π ∘ (gridTorus r).subtype))
    (u : Point → ℝ) (hperiod : Periodic u) (hu0 : u 0=0) (huf : u f=0)
    (hadd : ∀ x y, π (torusProjection x)+π (torusProjection y)=π (torusProjection (x+y)) →
      u x+u y=u (x+y)) : ∀ x, OnGrid r x → u x=0 := by
  let w : gridTorus r → ℝ := torusProfile u ∘ (gridTorus r).subtype
  have hp : MinimalProfile (gridElement r f hf) (π ∘ (gridTorus r).subtype) :=
    minimalProfile_comp (gridTorus r).subtype (gridElement r f hf) π hπ
  have hw := (grid_extreme_iff_kernel r hr _ _ hp).mp hext w
  have hw0 : w 0=0 := by
    change torusProfile u (0:PlaneTorus)=0
    rw [←map_zero torusProjection,torusProfile_pullback u hperiod,hu0]
  have hwf : w (gridElement r f hf)=0 := by
    exact (torusProfile_pullback u hperiod f).trans huf
  have hwadd : ∀ x y : gridTorus r,
      (π ∘ (gridTorus r).subtype) x+(π ∘ (gridTorus r).subtype) y=
        (π ∘ (gridTorus r).subtype) (x+y) → w x+w y=w (x+y) := by
    intro x y hxy
    exact periodic_additivity_descends π u hperiod hadd x y hxy
  have hwzero := hw hw0 hwf hwadd
  intro x hx
  have h := congrFun hwzero (gridElement r x hx)
  change torusProfile u (torusProjection x)=0 at h
  rwa [torusProfile_pullback u hperiod] at h

end Equivariant
