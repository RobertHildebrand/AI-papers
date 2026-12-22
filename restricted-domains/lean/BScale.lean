import BGrid
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

variable {I : Type} [Fintype I] [DecidableEq I]
theorem scale_of_box (q : Option I → ℕ) (pos : ∀ i, 0 < q i) (mx : ∀ i, q i ≤ q none)
    {C : ℝ} (ha : Andrews (Fintype.card I+1) C) :
    ∃ s, (∀ t, cost (fun i => q (some i)) (q none) s ≤ cost (fun i => q (some i)) (q none) t) ∧
      cost (fun i => q (some i)) (q none) s ≤ constD (Fintype.card I)*vnum (rect q) ∧
      (vnum (rect q):ℝ) ≤ C * cost (fun i => q (some i)) (q none) s := by
  let p := fun i => q (some i)
  have eq : q = sides p (q none) := by funext i; cases i <;> rfl
  obtain ⟨s,hs,hlo,_⟩ := grid_bounds (q:=p) (pos none) (fun i => pos (some i))
    (fun i => mx (some i)) ha
  rw [← eq] at hlo
  obtain ⟨B,hb,hv,he⟩ := (vertex_max (rect q)).1
  have hi := outer_bound ha B (show B ⊆ rect (sides p (q none)) by rw [← eq];exact hb) s
  have le : vnum (rect q) ≤ (outer B).card := he ▸ card_le_card hv
  exact ⟨s,hs,hlo,(Nat.cast_le.mpr le).trans hi⟩

end Body
