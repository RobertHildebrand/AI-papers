import Rates
noncomputable section
namespace ContinuousLot
variable (s : Stream) {n f k : ℕ} {U t : ℝ}
theorem fast (ht : 0 < t) (hu : 0 ≤ U) (hn : 0 < n) (hf : n ≤ f)
    (hy : 0 ≤ tail s U t f) (hk : 1+k*s.m ≤ n) :
    cost t (tail s U t) n - cost t (tail s U t) f ≤
    s.p*U*(s.p/(s.m:ℝ))^k := by
  have b := (loss s ht hn hf hy).2
  have d := le_trans (growth s k) (mul_le_mul_of_nonneg_left ((increasing s).monotone hk) s.hp.le)
  refine le_trans (le_trans b.1 b.2) ?_
  rw [← inv_div (s.m:ℝ) s.p,inv_pow,← div_eq_mul_inv]
  have hm : (0:ℝ) < s.m := by exact_mod_cast s.hm
  rw [div_le_div_iff₀ (pos s n hn) (pow_pos (div_pos hm s.hp) k)]
  linarith [mul_le_mul_of_nonneg_left d hu]

theorem critical (h : s.p ≤ s.m) (ht : 0 < t) (hu : 0 ≤ U) (hn : 0 < n) (hf : n ≤ f)
    (hy : 0 ≤ tail s U t f) :
    cost t (tail s U t) n - cost t (tail s U t) f ≤ s.p*U/n ∧
    (f:ℝ)*(f-1:ℝ)*t ≤ 2*s.p*U := by
  have b := (loss s ht hn hf hy).2
  refine ⟨le_trans (le_trans b.1 b.2) ?_,?_⟩
  · rw [div_le_div_iff₀ (pos s n hn) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (linear s h n) hu]
  · have e := reaches s U t (show 0 < f by omega)
    unfold S at e
    have a := mul_nonneg (nn s f) hy
    have l : Q s f*t ≤ U := by linarith
    linarith [mul_le_mul_of_nonneg_right (quad s h f) ht.le,mul_le_mul_of_nonneg_left l s.hp.le]

theorem cutoff (ht : 0 < t) (hk : 1+k*s.m < n) (hy : 0 ≤ tail s U t n) :
    ((s.m:ℝ)/s.p)^k*t ≤ s.p*U := by
  have h := earlier s ht.le (show 0 < 1+k*s.m+1 by omega) hk hy
  have e := (next s (show 0 < 1+k*s.m by omega)).mp h.1
  have b := reaches s U t (show 0 < 1+k*s.m by omega)
  unfold S at b
  have l : s.P (1+k*s.m)*t ≤ U := by
    linarith [mul_le_mul_of_nonneg_left e (nn s (1+k*s.m)),mul_nonneg (qnn s (1+k*s.m)) ht.le]
  linarith [mul_le_mul_of_nonneg_right (growth s k) ht.le,mul_le_mul_of_nonneg_left l s.hp.le]

theorem uncapped (hu : 0 ≤ U) (ht : 0 < t) :
    ∃ k, 0 < k ∧ Fits s.m k s.p t (tail s U t k) U ∧ tail s U t k < t ∧
    (∀ i, 0 < i → (0 ≤ tail s U t i ↔ i ≤ k)) ∧
    ∀ i, 0 < i → ∀ y, Fits s.m i s.p t y U → cost t (tail s U t) k ≤ i*t+y := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1+s.p*U/t)
  have h : 0 < N := by
    have hh := div_nonneg (mul_nonneg s.hp.le hu) ht.le
    exact_mod_cast (show (0:ℝ) < N by linarith)
  obtain ⟨k,hk,_,hy,e⟩ := choose s hu ht h
  have lt := e.resolve_left (by intro eq; subst k; exact (not_le.mpr hN) (stopBound s ht hk hy))
  have all (i : ℕ) (hi : 0 < i) : 0 ≤ tail s U t i ↔ i ≤ k := by
    constructor
    · intro he
      by_cases b : i ≤ k
      · exact b
      have h' := (earlier s ht.le (Nat.succ_pos k) (show k+1 ≤ i by omega) he).1
      exact False.elim ((not_le.mpr lt) ((next s hk).mp h'))
    · exact fun b => (earlier s ht.le hi b hy).1
  refine ⟨k,hk,(fixed s hk ht.le hy).1,lt,all,?_⟩
  intro i hi y fit
  by_cases b : i ≤ k
  · exact le_trans (earlier s ht.le hi b hy).2
      (by unfold cost; linarith [(fixed s hi ht.le ((all i hi).mpr b)).2 y fit])
  · have e : (k:ℝ)+1 ≤ i := by exact_mod_cast (show k+1 ≤ i by omega)
    unfold cost; linarith [mul_le_mul_of_nonneg_right e ht.le,fit.1]
#print axioms uncapped
#print axioms fast
#print axioms critical
#print axioms cutoff
end ContinuousLot
