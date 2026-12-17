import Windows
import Continuous
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
noncomputable section
open Finset
namespace ContinuousLot
def roll (m : ℕ) (f : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Ico (n-m) n, f j

theorem diff (m : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    roll m f (n+1) = roll m f n + f n - (if n < m then 0 else f (n-m)) := by
  unfold roll
  rw [sum_Ico_eq_sub _ (Nat.sub_le _ _), sum_Ico_eq_sub _ (Nat.sub_le _ _),sum_range_succ]
  split
  · next h => rw [show n+1-m = 0 by omega,show n-m = 0 by omega]; ring
  · next h => rw [show n+1-m = n-m+1 by omega,sum_range_succ]; ring

variable (s : Stream)
def Q (n : ℕ) := ∑ i ∈ range n, s.P i
def S (t y : ℝ) (n : ℕ) := s.P n*y + Q s n*t
def tail (U t : ℝ) (n : ℕ) := (U-Q s n*t)/s.P n

theorem mass (n : ℕ) : s.p*s.P n = roll s.m (fun j => 1+s.P j) n := by
  induction n with
  | zero => simp [roll,s.zero]
  | succ n ih =>
    rw [diff,← ih]
    have e := s.recP n
    split <;> rename_i h <;> simp [h] at e <;> linarith

theorem qstep (n : ℕ) : Q s (n+1) = Q s n + s.P n := sum_range_succ _ _
theorem qm (n : ℕ) : s.p*Q s n = roll s.m (fun j => (j:ℝ)+Q s j) n := by
  induction n with
  | zero => simp [Q,roll]
  | succ n ih =>
    rw [diff,← ih,qstep,mul_add,mass]
    unfold roll
    rw [sum_Ico_eq_sub _ (Nat.sub_le _ _)]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_range]
    unfold Q
    split
    · next h => rw [show n-s.m = 0 by omega]; simp
    · ring

theorem formula (t y : ℝ) (n : ℕ) :
    S s t y n = Windows.window s.m s.p t y id (S s t y) n := by
  unfold Windows.window
  simp only [id_eq, ← sum_div]
  rw [eq_div_iff s.hp.ne']
  unfold S
  have e (i : ℕ) : y + (s.P i*y + Q s i*t)+i*t = (1+s.P i)*y + (i+Q s i)*t := by ring
  simp only [e,sum_add_distrib,← sum_mul]
  have h := mass s n
  have k := qm s n
  unfold roll at h k
  simp only [sum_add_distrib] at h k
  rw [← h,← k]
  ring

theorem reaches (U t : ℝ) {n : ℕ} (hn : 0 < n) :
    S s t (tail s U t n) n = U := by
  unfold S tail
  rw [mul_div_cancel₀ _ (pos s n hn).ne']; ring

theorem recTail (U t : ℝ) (n : ℕ) (hn : 0 < n) :
    s.P (n+1)*tail s U t (n+1) = s.P n*(tail s U t n-t) := by
  have e := reaches s U t hn
  have f := reaches s U t (Nat.succ_pos n)
  unfold S at e f
  rw [qstep] at f
  linarith

theorem realConvex (U t : ℝ) (ht : 0 < t) (n : ℕ) (hn : 0 < n)
    (feas : 0 ≤ tail s U t (n+2)) :
    cost t (tail s U t) n - cost t (tail s U t) (n+1) ≥
      cost t (tail s U t) (n+1) - cost t (tail s U t) (n+2) ∧
    cost t (tail s U t) (n+1) - cost t (tail s U t) (n+2) ≥ 0 :=
  convex s t ht _ (recTail s U t) n hn feas
#print axioms realConvex
end ContinuousLot
