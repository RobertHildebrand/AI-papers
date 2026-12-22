import BSelect
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

open Submodule
theorem parity_basis (e : J ≃ Fin (Fintype.card J)) (D : ℕ → Set (J → ℤ))
    (hd : Antitone D) (T : ℕ) :
    ∃ a : J → J → ℤ, Submodule.span (ZMod 2) (Set.range (fun i => red 2 (a i))) = ⊤ ∧
      ∀ j, 0 < level D T (e j) → a j ∈ D (level D T (e j) - 1) := by
  let w := fun j => level D T (e j)
  let P := fun j => if w j = 0 then Set.univ else D (w j - 1)
  have hp (j) : (e j).val < Module.finrank (ZMod 2) (span (ZMod 2) (red 2 '' P j)) := by
    unfold P
    by_cases hj : w j = 0
    · rw [if_pos hj]
      have im : (red 2 '' (Set.univ : Set (J → ℤ))) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        refine ⟨fun i => (x i).val,Set.mem_univ _,?_⟩
        ext i; simp [red]
      rw [im,span_univ,finrank_top,Module.finrank_pi]; exact (e j).isLt
    · rw [if_neg hj]
      change (e j).val < rank D (w j - 1)
      by_contra! bad
      have sub : ((range T).filter fun k => (e j).val < rank D k) ⊆ range (w j-1) := by
        intro k hk
        apply mem_range.mpr
        by_contra! g
        exact (mem_filter.mp hk).2.not_ge ((finrank_mono
          (show W D k ≤ W D (w j-1) from span_mono (Set.image_mono (hd g)))).trans bad)
      have hh : w j ≤ w j-1 := (card_le_card sub).trans (card_range _).le
      omega
  obtain ⟨a,ha,hr⟩ := greedy e P hp univ
  refine ⟨a,?_,fun i hi => ?_⟩
  · have he : cols2 a univ = ⊤ := eq_of_le_of_finrank_le le_top (by
      rw [finrank_top,Module.finrank_pi];simpa using hr)
    simpa [cols2] using he
  · have g := ha i (mem_univ _)
    simpa [P,show w i ≠ 0 from hi.ne',w,hi.ne'] using g
end Body
