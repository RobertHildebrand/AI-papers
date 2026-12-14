import Std
import Init.Data.Rat.Lemmas

namespace JointCuts

def weightedSum : List (Rat × Rat) → Rat
  | [] => 0
  | (w, a) :: xs => w * a + weightedSum xs

theorem weightedSum_nonneg (xs : List (Rat × Rat))
    (h : ∀ p ∈ xs, 0 ≤ p.1 ∧ 0 ≤ p.2) : 0 ≤ weightedSum xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons p xs ih =>
    exact Rat.add_nonneg (Rat.mul_nonneg (h p (by simp)).1 (h p (by simp)).2)
      (ih (by intro p hp; exact h p (by simp [hp])))

/-- A certificate gives a universally valid implication, not just a numerical check. -/
theorem linear_certificate (X : Type) (rows : List (Rat × (X → Rat)))
    (target : X → Rat)
    (identity : ∀ x, target x = weightedSum (rows.map (fun p => (p.1, p.2 x))))
    (weights : ∀ p ∈ rows, 0 ≤ p.1) (x : X)
    (feasible : ∀ p ∈ rows, 0 ≤ p.2 x) : 0 ≤ target x := by
  rw [identity]
  apply weightedSum_nonneg
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  exact ⟨weights r hr, feasible r hr⟩

/-- The two base capacities cover every even dimension used in the paper. -/
theorem capacities_cover (d : Nat) (hd : 60 ≤ d) (heven : d % 2 = 0) :
    ∃ a b : Nat, d = 12*a + 14*b := by
  refine ⟨d/2/6 - d/2%6, d/2%6, ?_⟩
  omega

#print axioms capacities_cover

end JointCuts
