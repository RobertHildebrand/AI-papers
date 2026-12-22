import Threshold
open Finset
noncomputable section
namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]
theorem slope_only (K : ℕ) (hk : 0 < K) (m : I → ℕ) (hp : ∀ i, 0 < m i) :
    ∃ b, attainable K (fun j : Option I => Option.elim j b m) none (∏ i, (K*m i+1)) := by
  let b := ∑ i, tri (K*m i/2)
  let r := fun j : Option I => Option.elim j b m
  exact ⟨b,(exact_threshold K hk r hp).mpr (Nat.le_mul_of_pos_left b hk)⟩

theorem threshold_example (b : ℕ) :
    attainable 1 (fun j : Option Bool => Option.elim j b (fun _ => 4)) none 25 ↔ 6 ≤ b := by
  let m := fun j : Option Bool => Option.elim j b (fun _ => 4)
  simpa [capacity,threshold,tri,m,Fintype.sum_bool,Fintype.prod_bool] using
    (exact_threshold 1 (by decide) m (fun _ => by change 0 < (4 : ℕ); decide))
end Grid

