import Deadline
import Bounds
noncomputable section
namespace ContinuousLot
variable (s : Stream)
theorem noWait (t y : ℝ) (n : ℕ) :
    s.p * (S s t y (n+1) - S s t y n) =
      (y+S s t y n+n*t) -
       (if n < s.m then 0 else (y+S s t y (n-s.m)+(↑(n-s.m:ℕ):ℝ)*t)) := by
  rw [← sumcap s t y (n+1),diff,sumcap,sub_right_comm,add_sub_cancel_left]
  unfold cap
  split <;> simp [mul_sub,mul_div_cancel₀ _ s.hp.ne']
theorem stepCost (U t : ℝ) (n : ℕ) (hn : 0 < n) :
    cost t (tail s U t) (n+1) - cost t (tail s U t) n =
      alpha s (n+1)/s.P (n+1)*(t-tail s U t n) := by
  unfold cost
  rw [alpha,div_mul_eq_mul_div,eq_div_iff (pos s (n+1) (by omega)).ne']
  push_cast; linarith [recTail s U t n hn]

theorem firstBlock (n : ℕ) (hn : n ≤ s.m) :
    1+s.P n = ((s.p+1)/s.p)^n := by
  induction n with
  | zero => simp [s.zero]
  | succ n ih =>
    have e := s.recP n
    rw [ite_eq_left (show n < s.m by omega)] at e
    rw [pow_succ,← ih (by omega),← mul_div_assoc,eq_div_iff s.hp.ne']
    linarith
#print axioms noWait
#print axioms stepCost
end ContinuousLot
namespace FloorReal
open ContinuousLot Finset
theorem etaBounds (s : Stream) {t : ℝ} (ht : 0 < t) (U n : ℕ) (hn : 0 < n)
    (hy : 0 ≤ tail s U t n) :
    tail s U t n ≤ eta s.m s.p t U n ∧ eta s.m s.p t U n < tail s U t n + s.p := by
  have a := least (U := U) s.hm s.hp ht.le hn
  constructor
  · let y := eta s.m s.p t U n
    have h : ∀ k, G s.m s.p t y k ≤ S s t y k := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        rw [eq,← sumcap]
        apply sum_le_sum
        intro j hj
        have l := monoN s.m s.p t s.hp ht.le y (Nat.zero_le j)
        rw [zero] at l
        have h0 : 0 ≤ y := a.1.1
        have w0 : 0 ≤ w s.m s.p t y j :=
          div_nonneg (add_nonneg (add_nonneg h0 l) (mul_nonneg (Nat.cast_nonneg _) ht.le)) s.hp.le
        apply le_trans (Nat.floor_le w0)
        unfold w ContinuousLot.cap
        rw [div_le_div_iff_of_pos_right s.hp]
        linarith [ih j (mem_Ico.mp hj).2]
    have g := le_trans a.1.2 (h n)
    unfold S at g
    change tail s U t n ≤ y
    unfold tail
    rw [div_le_iff₀ (pos s n hn)]; linarith
  · obtain ⟨z,hz,lt,e⟩ := strictRound s ht.le hy n
    rw [reaches s _ _ hn] at e
    exact lt_of_le_of_lt (a.2 ⟨hz,e⟩) lt
#print axioms etaBounds
end FloorReal
