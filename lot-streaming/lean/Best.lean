import Mathlib.Tactic.LinearCombination
import RealShop
noncomputable section
namespace ContinuousLot

def coeff (m : ℕ) (p : ℝ) : ℕ → ℝ
| 0 => 0
| n+1 => coeff m p n + (coeff m p n + if n < m then 1 else -coeff m p (n-m))/p
termination_by n => n
decreasing_by all_goals omega

def make (m : ℕ) (p : ℝ) (hm : 0 < m) (hp : 0 < p) : Stream where
  m := m
  p := p
  hm := hm
  hp := hp
  P := coeff m p
  zero := by rw [coeff]
  recP := by
    intro n
    rw [coeff,add_sub_cancel_left,mul_div_cancel₀ _ hp.ne']

variable (s : Stream) {U t : ℝ}
def alpha : ℕ → ℝ
| 0 => 1
| n+1 => s.P (n+1) - s.P n

theorem alphaSum (n : ℕ) : ∑ i ∈ Finset.range (n+1), alpha s i = 1+s.P n := by
  induction n with
  | zero => simp [alpha,s.zero]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,alpha]
    ring

theorem alphaRec (n : ℕ) : s.p * alpha s (n+1) = roll s.m (alpha s) (n+1) := by
  rw [alpha,s.recP]
  unfold roll
  rw [Finset.sum_Ico_eq_sub _ (Nat.sub_le _ _),alphaSum]
  split
  · next h => rw [show n+1-s.m = 0 by omega]; simp [add_comm]
  · next h => rw [show n+1-s.m = n-s.m+1 by omega,alphaSum]; ring

theorem increments (t y : ℝ) (n : ℕ) :
    S s t y (n+1) - S s t y n = alpha s (n+1)*y + t*s.P n := by
  unfold S; rw [alpha,qstep]; ring

theorem first (U t : ℝ) : tail s U t 1 = s.p*U := by
  have h := s.recP 0
  simp [s.zero,s.hm] at h
  unfold tail
  rw [div_eq_iff (pos s 1 (by decide)).ne']
  simp [Q,s.zero]; linear_combination -U*h

theorem next {n : ℕ} (hn : 0 < n) :
    0 ≤ tail s U t (n+1) ↔ t ≤ tail s U t n := by
  rw [← mul_nonneg_iff_of_pos_left (pos s (n+1) (by omega)),recTail s U t n hn,
    mul_nonneg_iff_of_pos_left (pos s n hn),sub_nonneg]

theorem decrease {n : ℕ} (hn : 0 < n) (hy : 0 ≤ tail s U t (n+1)) :
    t + tail s U t (n+1) ≤ tail s U t n := by
  apply le_of_mul_le_mul_left _ (pos s n hn)
  linarith [mul_le_mul_of_nonneg_right (increasing s (Nat.lt_succ_self n)).le hy,
    recTail s U t n hn]

theorem earlier {n i : ℕ} (ht : 0 ≤ t) (hi : 0 < i) (le : i ≤ n)
    (hy : 0 ≤ tail s U t n) :
    0 ≤ tail s U t i ∧ cost t (tail s U t) n ≤ cost t (tail s U t) i := by
  induction n,le using Nat.le_induction with
  | base => exact ⟨hy,le_rfl⟩
  | succ n h ih =>
    have e := decrease s (by omega) hy
    obtain ⟨a,b⟩ := ih (by linarith)
    refine ⟨a,le_trans ?_ b⟩
    unfold cost; push_cast; linarith

theorem choose (hu : 0 ≤ U) (_ht : 0 < t) {N : ℕ} (hN : 0 < N) :
    ∃ k, 0 < k ∧ k ≤ N ∧ 0 ≤ tail s U t k ∧ (k = N ∨ tail s U t k < t) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; exact ⟨1,by omega,le_rfl,by rw [first]; exact mul_nonneg s.hp.le hu,Or.inl rfl⟩
    obtain ⟨k,hk,le,hy,e⟩ := ih (by omega)
    by_cases b : tail s U t k < t
    · exact ⟨k,hk,by omega,hy,Or.inr b⟩
    have eq := e.resolve_right b
    subst k
    exact ⟨n+1,by omega,le_rfl,(next s hk).mpr (le_of_not_gt b),Or.inl rfl⟩

theorem optimum (hu : 0 ≤ U) (ht : 0 < t) {N : ℕ} (hN : 0 < N) :
    ∃ k, 0 < k ∧ k ≤ N ∧ Fits s.m k s.p t (tail s U t k) U ∧
    ∀ i, 0 < i → i ≤ N → ∀ y, Fits s.m i s.p t y U →
      cost t (tail s U t) k ≤ i*t+y := by
  obtain ⟨k,hk,le,hy,last⟩ := choose s hu ht hN
  refine ⟨k,hk,le,(fixed s hk ht.le hy).1,?_⟩
  intro i hi hN' y fit
  by_cases b : i ≤ k
  · obtain ⟨a,e⟩ := earlier s ht.le hi b hy
    exact le_trans e (by unfold cost; linarith [(fixed s hi ht.le a).2 y fit])
  · have e := last.resolve_left (by omega)
    have g : (k:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show k+1 ≤ i by omega)
    unfold cost; linarith [mul_le_mul_of_nonneg_right g ht.le,fit.1]
#print axioms make
#print axioms optimum
#print axioms alphaRec
end ContinuousLot
