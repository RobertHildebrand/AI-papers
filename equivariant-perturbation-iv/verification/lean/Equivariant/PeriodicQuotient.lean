import Equivariant.GridArithmetic
import Equivariant.GroupFinsupp

namespace Equivariant

def integerLattice : AddSubgroup Point where
  carrier := OnGrid 1
  zero_mem' := ⟨0,0,by ext <;> simp⟩
  add_mem' := OnGrid.add
  neg_mem' := OnGrid.neg

abbrev PlaneTorus := Point ⧸ integerLattice

def torusProjection : Point →+ PlaneTorus := QuotientAddGroup.mk' integerLattice

lemma torusProjection_surjective : Function.Surjective torusProjection :=
  QuotientAddGroup.mk'_surjective integerLattice

lemma torusProjection_eq_iff (x y : Point) :
    torusProjection x=torusProjection y ↔ OnGrid 1 (x-y) := by
  have h : torusProjection (x-y)=0 ↔ OnGrid 1 (x-y) :=
    QuotientAddGroup.eq_zero_iff (x-y)
  rwa [map_sub,sub_eq_zero] at h

lemma periodic_equal_fibers (u : Point → ℝ) (hu : Periodic u)
    (x y : Point) (h : torusProjection x=torusProjection y) : u x=u y := by
  obtain ⟨i,j,hij⟩ := (torusProjection_eq_iff x y).mp h
  simp only [Nat.cast_one,div_one] at hij
  have he : x=y+((i:ℝ),(j:ℝ)) := by rw [←hij]; abel
  rw [he,hu y i j]

noncomputable def torusRepresentative (t : PlaneTorus) : Point :=
  Classical.choose (torusProjection_surjective t)

lemma torusRepresentative_spec (t : PlaneTorus) :
    torusProjection (torusRepresentative t)=t := Classical.choose_spec (torusProjection_surjective t)

noncomputable def torusProfile (u : Point → ℝ) : PlaneTorus → ℝ := u ∘ torusRepresentative

lemma torusProfile_pullback (u : Point → ℝ) (hu : Periodic u) (x : Point) :
    torusProfile u (torusProjection x)=u x :=
  periodic_equal_fibers u hu _ x (torusRepresentative_spec _)

lemma torus_pullback_periodic (π : PlaneTorus → ℝ) : Periodic (π ∘ torusProjection) := by
  intro x i j
  apply congrArg π
  apply (torusProjection_eq_iff _ _).mpr
  exact ⟨i,j,by simp⟩

/-- Periodicity means precisely that a function descends to R²/Z². -/
theorem periodic_iff_torus_profile (u : Point → ℝ) :
    Periodic u ↔ ∃ π : PlaneTorus → ℝ, π ∘ torusProjection=u := by
  constructor
  · intro hu
    exact ⟨torusProfile u,funext (torusProfile_pullback u hu)⟩
  · rintro ⟨π,rfl⟩
    exact torus_pullback_periodic π

lemma groupEvaluation_map {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (φ : G → H) (π : H → ℝ) (xs : List G) :
    groupEvaluation (xs.map φ) π=groupEvaluation xs (π ∘ φ) := by
  simp [groupEvaluation_eq_sum,List.map_map]

/-- The original plane formulation has integer congruence of the sum,
rather than equality of real vectors. -/
def PeriodicGroupValid (f : Point) (u : Point → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧ ∀ xs : List Point, OnGrid 1 (xs.sum-f) → 1 ≤ groupEvaluation xs u

/-- The quotient-group validity definition is equivalent to the periodic
plane definition, with every finite integer vector accounted for. -/
theorem torus_valid_iff (f : Point) (π : PlaneTorus → ℝ) :
    GroupValid (torusProjection f) π ↔ PeriodicGroupValid f (π ∘ torusProjection) := by
  constructor
  · rintro ⟨hn,hv⟩
    refine ⟨fun x => hn _,?_⟩
    intro xs hs
    have hsum : (xs.map torusProjection).sum=torusProjection f := by
      rw [←map_list_sum]
      exact (torusProjection_eq_iff xs.sum f).mpr hs
    simpa only [groupEvaluation_map] using hv (xs.map torusProjection) hsum
  · rintro ⟨hn,hv⟩
    refine ⟨?_,?_⟩
    · intro t
      obtain ⟨x,rfl⟩ := torusProjection_surjective t
      exact hn x
    · intro xs hs
      let ys := xs.map torusRepresentative
      have hmap : ys.map torusProjection=xs := by
        simp [ys,List.map_map,Function.comp_def,torusRepresentative_spec]
      have hsum : torusProjection ys.sum=torusProjection f := by
        rw [map_list_sum,hmap,hs]
      have h := hv ys ((torusProjection_eq_iff _ _).mp hsum)
      rw [←groupEvaluation_map,hmap] at h
      exact h

end Equivariant
