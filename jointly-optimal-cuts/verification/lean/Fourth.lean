import Mathlib

namespace JointCuts

/-- With endpoint T and first step at most 2 in scaled coordinates,
all regular steps of length at least four in the lower half cost at least 3. -/
theorem fourth_lower_half (P : ℕ → ℝ) (T j : ℕ)
    (ht : 25 ≤ T) (hj : 4 ≤ j) (hb : 2*j ≤ T)
    (endpt : P T = T) (h0 : P 0 = 0) (h1 : P 1 ≤ 2)
    (hs : ∀ i k, i+k ≤ T → P (i+k) ≤ P i + P k) : 3 ≤ P j := by
  have unit (i : ℕ) (hi : i ≤ T) : P i ≤ 2*i := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      have h := hs i 1 hi
      push_cast
      linarith [ih (by omega)]
  let k := T/j
  let r := T%j
  have he : r + j*k = T := Nat.mod_add_div T j
  have hr : r < j := Nat.mod_lt _ (by omega)
  have hk : 2 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr hb
  have ar : r ≤ (j-3)*k := by
    by_cases h : j=4
    · subst j
      simp only [Nat.reduceSub, one_mul]
      omega
    · have := Nat.mul_le_mul_left (j-3) hk
      omega
  have bound (n : ℕ) (h : r+j*n ≤ T) : P (r+j*n) ≤ 2*r + n*P j := by
    induction n with
    | zero => simpa using unit r (by simpa using h)
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc] at h ⊢
      push_cast
      linarith [hs (r+j*n) j h, ih (by omega)]
  have H := bound k he.le
  rw [he,endpt] at H
  have hprod : 3*k ≤ j*k := Nat.mul_le_mul_right k (by omega)
  rw [Nat.sub_mul] at ar
  have hmul : (3:ℝ)*k+2*r ≤ T := by
    exact_mod_cast (show 3*k+2*r ≤ T by omega)
  by_contra! bad
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  nlinarith [mul_pos kp (sub_pos.mpr bad)]

/-- Upper-half steps are bounded by symmetry, or by doubling into the tail. -/
theorem fourth_upper_half (P : ℕ → ℝ) (T j : ℕ)
    (ht : 25 ≤ T) (hr : j ≤ T)
    (symm : P j + P (T-j) = T) (hu : P (T-j) ≤ 2*((T-j:ℕ):ℝ))
    (tail : 2*j ≤ T+2 → (T:ℝ)/4 ≤ 2*P j) : 3 ≤ P j := by
  by_cases h : 2*j ≤ T+2
  · have h25 : (25:ℝ) ≤ T := by exact_mod_cast ht
    linarith [tail h]
  · rw [Nat.cast_sub hr] at hu
    have h3 : (T:ℝ)+3 ≤ 2*j := by exact_mod_cast (show T+3 ≤ 2*j by omega)
    linarith

end JointCuts
