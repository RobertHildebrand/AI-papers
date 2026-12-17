import AllSlots
noncomputable section
open Finset
namespace ContinuousLot
variable (s : Stream)
theorem nn (n : ℕ) : 0 ≤ s.P n := by simpa [s.zero] using (increasing s).monotone (Nat.zero_le n)
theorem qnn (n : ℕ) : 0 ≤ Q s n := sum_nonneg (fun i _ => nn s i)
theorem unitP : s.p*s.P 1 = 1 := by
  have h := s.recP 0; simpa [s.zero,s.hm] using h

theorem block (n : ℕ) : (s.m:ℝ)*(1+s.P n) ≤ s.p*s.P (n+s.m) := by
  rw [mass]; unfold roll
  rw [Nat.add_sub_cancel]
  have h := sum_le_sum (s := Ico n (n+s.m)) (f := fun _ => 1+s.P n)
    (g := fun j => 1+s.P j) (fun j hj => by
      have := (increasing s).monotone (mem_Ico.mp hj).1; linarith)
  simpa [sum_const,nsmul_eq_mul] using h

theorem linear (h : s.p ≤ s.m) (n : ℕ) : (n:ℝ) ≤ s.p*s.P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n ≤ s.m
    · rw [mass]; unfold roll; rw [Nat.sub_eq_zero_of_le e]
      have g := sum_le_sum (s := Ico 0 n) (f := fun _ => (1:ℝ)) (g := fun j => 1+s.P j)
        (fun j _ => by linarith [nn s j])
      simpa using g
    · have hm := s.hm
      have a := ih (n-s.m) (by omega)
      have b := block s (n-s.m)
      rw [Nat.sub_add_cancel (by omega)] at b
      rw [Nat.cast_sub (by omega)] at a
      linarith [mul_le_mul_of_nonneg_right h (nn s (n-s.m))]

theorem quad (h : s.p ≤ s.m) (n : ℕ) :
    (n:ℝ)*(n-1:ℝ) ≤ 2*s.p*Q s n := by
  induction n with
  | zero => simp [Q]
  | succ n ih => rw [qstep]; push_cast; linarith [linear s h n]

theorem growth (k : ℕ) : ((s.m:ℝ)/s.p)^k ≤ s.p*s.P (1+k*s.m) := by
  induction k with
  | zero => simp [unitP]
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul,← Nat.add_assoc]
    have h := mul_le_mul_of_nonneg_right ih (div_nonneg (Nat.cast_nonneg s.m) s.hp.le)
    rw [show s.p*s.P (1+k*s.m)*(s.m/s.p) = s.m*s.P (1+k*s.m) by
      have := s.hp; field_simp] at h
    linarith [block s (1+k*s.m),Nat.cast_nonneg (α := ℝ) s.m]

def limP := s.m/(s.p-(s.m:ℝ))
theorem ceiling (h : (s.m:ℝ) < s.p) (n : ℕ) : s.P n ≤ limP s := by
  have a := sum_le_sum (s := Ico (n-s.m) n) (f := fun j => 1+s.P j)
    (g := fun _ => 1+s.P n) (fun j hj => by
      have := (increasing s).monotone (mem_Ico.mp hj).2.le; linarith)
  have b := mass s n
  unfold roll at b
  rw [← b,sum_const,nsmul_eq_mul,Nat.card_Ico] at a
  have e : ((n-(n-s.m) : ℕ):ℝ) ≤ s.m := by exact_mod_cast (show n-(n-s.m) ≤ s.m by omega)
  unfold limP
  rw [le_div_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ 1+s.P n by linarith [nn s n])]

theorem geometric (h : (s.m:ℝ) < s.p) (k : ℕ) :
    limP s - s.P (k*s.m) ≤ limP s * ((s.m:ℝ)/s.p)^k := by
  induction k with
  | zero => simp [s.zero]
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (div_nonneg (Nat.cast_nonneg _) s.hp.le))
    rw [← mul_div_assoc,le_div_iff₀ s.hp]
    have e : limP s*(s.p-s.m) = s.m := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    linarith [block s (k*s.m)]

variable {n f : ℕ} {U t : ℝ}
theorem loss (ht : 0 < t) (hn : 0 < n) (hf : n ≤ f) (hy : 0 ≤ tail s U t f) :
    0 ≤ cost t (tail s U t) n - cost t (tail s U t) f ∧
    cost t (tail s U t) n - cost t (tail s U t) f ≤ tail s U t n ∧
    tail s U t n ≤ U/s.P n := by
  obtain ⟨_,a⟩ := earlier s ht.le hn hf hy
  refine ⟨sub_nonneg.mpr a,?_,?_⟩
  · unfold cost
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hf) ht.le]
  · unfold tail; rw [div_le_div_iff_of_pos_right (pos s n hn)]
    linarith [mul_nonneg (qnn s n) ht.le]

theorem decay (h : (s.m:ℝ) < s.p) (ht : 0 < t) (hu : 0 ≤ U)
    (hn : 0 < n) (hf : n ≤ f) (hy : 0 ≤ tail s U t f) (k : ℕ) (hk : k*s.m ≤ n) :
    cost t (tail s U t) n - cost t (tail s U t) f ≤
      U*s.p*((s.m:ℝ)/s.p)^k := by
  have hq : Q s f - Q s n ≤ ((f:ℝ)-n)*s.P f := by
    unfold Q; rw [← sum_Ico_eq_sub _ hf]
    have a := sum_le_sum (s := Ico n f) (f := s.P) (g := fun _ => s.P f)
      (fun j hj => (increasing s).monotone (mem_Ico.mp hj).2.le)
    simpa [sum_const,nsmul_eq_mul,Nat.cast_sub hf] using a
  have e := reaches s U t hn
  have g := reaches s U t (show 0 < f by omega)
  unfold S at e g
  have a := mul_le_mul_of_nonneg_right hq ht.le
  have b := (loss s ht hn hf hy).2.2
  have p1 := unitP s
  have hpn : 1 ≤ s.p*s.P n := by
    rw [← p1]; exact mul_le_mul_of_nonneg_left ((increasing s).monotone hn) s.hp.le
  have ty : tail s U t n ≤ U*s.p := by
    apply le_trans b
    rw [div_le_iff₀ (pos s n hn)]
    linarith [mul_le_mul_of_nonneg_left hpn hu]
  let D := cost t (tail s U t) n - cost t (tail s U t) f
  have bd : D*s.P f ≤ (s.P f-s.P n)*tail s U t n := by
    unfold D cost; linarith
  have d := mul_le_mul_of_nonneg_left ty (sub_nonneg.mpr ((increasing s).monotone hf))
  have hL : 0 < limP s := lt_of_lt_of_le (pos s n hn) (ceiling s h n)
  have w : s.P f - s.P n ≤ s.P f*((s.m:ℝ)/s.p)^k := by
    apply le_of_mul_le_mul_left _ hL
    have w1 := mul_le_mul_of_nonneg_left (geometric s h k) (nn s f)
    have w2 := mul_le_mul_of_nonneg_right (ceiling s h f) (nn s n)
    have w3 := mul_le_mul_of_nonneg_left ((increasing s).monotone hk) (nn s f)
    linarith only [w1,w2,w3]
  have v := mul_le_mul_of_nonneg_right w (mul_nonneg hu s.hp.le)
  apply le_of_mul_le_mul_right _ (pos s f (by omega))
  unfold D at bd
  linarith only [bd,d,v]
#print axioms decay
#print axioms growth
#print axioms quad
end ContinuousLot
