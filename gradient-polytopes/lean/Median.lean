import Minimal
namespace Slope
open Set
noncomputable section
variable {V : Type} [NormedAddCommGroup V] {L : AddSubgroup V} {b : V} {π : V → ℝ}
theorem third (s : ∀ x, π x + π (b-x) = 1)
    (h : ∀ x, π x < 1/3 → ∀ y, π (x+y) ≤ π x + π y) : Subadd π := by
  intro x y
  by_cases a : π x < 1/3
  · exact h x a y
  by_cases c : π y < 1/3
  · rw [add_comm,add_comm (π x)]; exact h y c x
  by_contra! fail
  have e := s (x+y)
  have v := h (b-(x+y)) (by linarith) x
  rw [show b-(x+y)+x=b-y by abel] at v
  linarith [s y]

def clip (b : V) (d h : V → ℝ) (x : V) := min (d x) (max (h x) (1-d (b-x)))
def Periods (L : AddSubgroup V) (f : V → ℝ) := ∀ x z, z ∈ L → f (x+z)=f x
def Controlled (d f : V → ℝ) := ∀ x y, f (x+y) ≤ d x + f y

theorem medianMinimal {d h : V → ℝ} (nd : ∀ x, 0 ≤ d x) (z : d 0=0)
    (pd : Periods L d) (sd : Subadd d) (hit : 1 ≤ d b)
    (ph : Periods L h) (sh : ∀ x, h x + h (b-x) = 1)
    (low : ∀ x, 1/3 ≤ h x) (lip : Controlled d h) :
    MinimalValid L b (clip b d h) := by
  have symm (x : V) : clip b d h x + clip b d h (b-x) = 1 := by
    have a := sd x (b-x)
    rw [add_sub_cancel] at a
    simp only [clip,sub_sub_cancel,min_def,max_def]
    split_ifs <;> linarith [sh x]
  apply Laws.minimal
  refine ⟨?_,?_,?_,third symm ?_,symm⟩
  · intro x; exact le_min (nd x) (le_max_of_le_left (by linarith [low x]))
  · rw [clip,z,min_eq_left (le_max_of_le_left (by linarith [low 0]))]
  · intro x t ht
    unfold clip
    rw [pd _ _ ht,ph _ _ ht,show b-(x+t)=b-x+(-t) by abel,pd _ _ (L.neg_mem ht)]
  · intro x hx y
    have e : clip b d h x = d x := by
      unfold clip at hx ⊢
      apply min_eq_left
      exact le_of_not_gt fun k => by rw [min_eq_right k.le] at hx; linarith [low x,le_max_left (h x) (1-d (b-x))]
    rw [e,clip,clip,add_min]
    apply le_min
    · exact (min_le_left _ _).trans (sd _ _)
    apply (min_le_right _ _).trans
    rw [add_max]
    have a := sd x (b-(x+y))
    rw [show x+(b-(x+y))=b-y by abel] at a
    exact max_le_max (lip _ _) (by linarith)

theorem medianNear {d h : V → ℝ} (x : V) (a : d x < 1/3) (low : 1/3 ≤ h x) :
    clip b d h x = d x := min_eq_left (le_max_of_le_left (a.le.trans low))
end
end Slope
