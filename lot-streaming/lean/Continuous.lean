import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace ContinuousLot
structure Stream where
  p : ℝ
  m : ℕ
  P : ℕ → ℝ
  hp : 0 < p
  hm : 0 < m
  zero : P 0 = 0
  recP : ∀ n, p * (P (n+1) - P n) = P n + (if n < m then 1 else -P (n-m))

variable (s : Stream)
theorem increasing : StrictMono s.P := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have prev : ∀ i, i ≤ n → s.P i ≤ s.P n := by
      intro i hi
      suffices ∀ j, i ≤ j → j ≤ n → s.P i ≤ s.P j from this n hi le_rfl
      intro j hij
      induction j,hij using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ step =>
        intro hj
        exact le_trans (step (by omega)) (ih j (by omega)).le
    have e := s.recP n
    have hpos : 0 < s.p * (s.P (n+1)-s.P n) := by
      rw [e]
      split
      · linarith [prev 0 (Nat.zero_le _), s.zero]
      · have hm := s.hm
        linarith [ih (n-s.m) (by omega),prev (n-s.m+1) (by omega)]
    exact sub_pos.mp (pos_of_mul_pos_right hpos s.hp.le)

theorem pos (n : ℕ) (hn : 0 < n) : 0 < s.P n := by
  simpa [s.zero] using increasing s hn

theorem ratios (n : ℕ) : ∀ i ≤ n, s.P i * s.P (n+1) ≤ s.P (i+1) * s.P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    by_cases eq : i = n
    · subst i; exact le_of_eq (mul_comm _ _)
    cases n with
    | zero => omega
    | succ k =>
      have hk := pos s (k+1) (by omega)
      have adj : s.P k * s.P (k+2) ≤ s.P (k+1) * s.P (k+1) := by
        apply le_of_mul_le_mul_left _ s.hp
        have e := s.recP k
        have f := s.recP (k+1)
        have h0 : 0 ≤ s.P k := by simpa [s.zero] using (increasing s).monotone (Nat.zero_le k)
        by_cases a : k+1 < s.m
        · rw [ite_eq_left a] at f
          rw [ite_eq_left (show k < s.m by omega)] at e
          linarith only [congrArg (· * s.P k) f, congrArg (· * s.P (k+1)) e,
            increasing s (Nat.lt_succ_self k)]
        rw [ite_eq_right a] at f
        by_cases b : k < s.m
        · rw [ite_eq_left b] at e
          rw [show k+1-s.m = 0 by omega, s.zero] at f
          linarith only [congrArg (· * s.P k) f, congrArg (· * s.P (k+1)) e,hk]
        rw [ite_eq_right b] at e
        rw [show k+1-s.m = k-s.m+1 by omega] at f
        linarith only [congrArg (· * s.P k) f, congrArg (· * s.P (k+1)) e,
          ih k (by omega) (k-s.m) (by omega)]
      have h0 : 0 ≤ s.P i := by simpa [s.zero] using (increasing s).monotone (Nat.zero_le i)
      apply le_of_mul_le_mul_left _ hk
      linarith only [mul_le_mul_of_nonneg_left adj (pos s (i+1) (by omega)).le,
        mul_le_mul_of_nonneg_right (ih k (by omega) i (by omega)) (pos s (k+2) (by omega)).le]

-- Costs have the common constant U removed.
def cost (t : ℝ) (y : ℕ → ℝ) (n : ℕ) := n*t + y n

theorem convex (t : ℝ) (ht : 0 < t) (y : ℕ → ℝ)
    (recY : ∀ j, 0 < j → s.P (j+1)*y (j+1) = s.P j*(y j-t))
    (n : ℕ) (hn : 0 < n) (feas : 0 ≤ y (n+2)) :
    cost t y n - cost t y (n+1) ≥ cost t y (n+1) - cost t y (n+2) ∧
    cost t y (n+1) - cost t y (n+2) ≥ 0 := by
  have h1 := pos s n hn
  have h2 := pos s (n+1) (by omega)
  have e := recY n hn
  have f := recY (n+1) (by omega)
  have h3 := increasing s (Nat.lt_succ_self (n+1))
  have h4 := increasing s (Nat.lt_succ_self n)
  have dy : y (n+2) ≤ y (n+1)-t := by
    apply le_of_mul_le_mul_left _ h2
    linarith only [f,mul_le_mul_of_nonneg_right h3.le feas]
  unfold cost
  push_cast
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos h1 h2)
    have lc := ratios s (n+1) n (by omega)
    linarith only [congrArg (· * s.P (n+1)) e,congrArg (· * s.P n) f,
      mul_le_mul_of_nonneg_right lc feas,
      mul_nonneg (mul_nonneg h2.le (sub_nonneg.mpr h4.le))
        (show 0 ≤ y (n+1)-y (n+2) by linarith)]
  · linarith
#print axioms convex
end ContinuousLot
