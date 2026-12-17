import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace Windows
noncomputable def window (m : ℕ) (p t y : ℝ) (round : ℝ → ℝ) (S : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.Ico (n-m) n, round ((y + S j + j*t)/p)

theorem compare {m : ℕ} {p t y z : ℝ} (_hp : 0 < p) {f g S T}
    (lo : ∀ n, S n ≤ window m p t y f S n)
    (hi : ∀ n, window m p t z g T n ≤ T n)
    (step : ∀ u v : ℝ, u ≤ v → f ((y+u)/p) ≤ g ((z+v)/p)) :
    ∀ n, S n ≤ T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine le_trans (lo n) (le_trans ?_ (hi n))
    apply Finset.sum_le_sum
    intro j hj
    rw [add_assoc,add_assoc z]
    exact step _ _ (by have := ih j (Finset.mem_Ico.mp hj).2; linarith)
    
noncomputable def down (x : ℝ) : ℝ := ⌊x⌋
noncomputable def fromLeft (x : ℝ) : ℝ := (⌈x⌉ : ℝ) - 1

theorem gap {m : ℕ} {p t y : ℝ} (hp : 0 < p) {A G C L : ℕ → ℝ}
    (a : ∀ n, A n = window m p t (y-p) id A n)
    (g : ∀ n, G n = window m p t y down G n)
    (c : ∀ n, C n = window m p t y id C n)
    (l : ∀ n, L n = window m p t y fromLeft L n)
    (n : ℕ) : A n ≤ L n ∧ L n ≤ G n ∧ G n ≤ C n := by
  refine ⟨compare hp (fun i => (a i).le) (fun i => (l i).ge) ?_ n,
    compare hp (fun i => (l i).le) (fun i => (g i).ge) ?_ n,
    compare hp (fun i => (g i).le) (fun i => (c i).ge) ?_ n⟩
  · intro u v huv
    unfold fromLeft id
    have h := Int.le_ceil ((y+v)/p)
    have e : (y-p+u)/p ≤ (y+v)/p-1 := by
      rw [div_sub_one hp.ne', div_le_div_iff_of_pos_right hp]; linarith
    linarith
  · intro u v huv
    have e : (y+u)/p ≤ (y+v)/p := by rw [div_le_div_iff_of_pos_right hp]; linarith
    have h := Int.lt_floor_add_one ((y+v)/p)
    have b : ⌈(y+u)/p⌉ ≤ ⌊(y+v)/p⌋ + 1 := by
      apply Int.ceil_le.mpr
      push_cast; linarith
    unfold fromLeft down
    have bb := Int.cast_le (R := ℝ) |>.mpr b
    push_cast at bb; linarith
  · intro u v huv
    exact le_trans (Int.floor_le _) ((div_le_div_iff_of_pos_right hp).mpr (by linarith))
#print axioms gap
end Windows
