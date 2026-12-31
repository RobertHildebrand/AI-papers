import Mathlib

namespace Equivariant

/-- Nonnegative local additivity gives monotonicity on a positive interval. -/
lemma local_additive_monotone (g : ℝ → ℝ) (δ : ℝ)
    (hnonneg : ∀ t ∈ Set.Icc (0:ℝ) δ, 0 ≤ g t)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s+t ≤ δ → g (s+t)=g s+g t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ δ) : g s ≤ g t := by
  have he := hadd s (t-s) hs (sub_nonneg.mpr hst) (by linarith)
  have hn := hnonneg (t-s) ⟨by linarith,by linarith⟩
  rw [add_sub_cancel] at he
  linarith

lemma local_additive_nat (g : ℝ → ℝ) (δ : ℝ) (h0 : g 0=0)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s+t ≤ δ → g (s+t)=g s+g t)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : (n:ℝ)*t ≤ δ) : g ((n:ℝ)*t)=(n:ℝ)*g t := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have he : ((n+1:ℕ):ℝ)*t=(n:ℝ)*t+t := by push_cast; ring
    have hnt : (n:ℝ)*t ≤ δ := by rw [he] at hn; linarith
    rw [he,hadd ((n:ℝ)*t) t (mul_nonneg (Nat.cast_nonneg _) ht) ht (he ▸ hn),ih hnt]
    push_cast
    ring

/-- A linear upper bound is enough for the paper's regularity argument.
It avoids proving the stronger exact Cauchy-linearity conclusion by rational
subdivision. The explicit factor 2 is harmless for Lipschitz continuity. -/
theorem nonnegative_local_additive_bound (g : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hnonneg : ∀ t ∈ Set.Icc (0:ℝ) δ, 0 ≤ g t)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s+t ≤ δ → g (s+t)=g s+g t) :
    ∀ t ∈ Set.Icc (0:ℝ) δ, g t ≤ (2*g δ/δ)*t := by
  have h0 : g 0=0 := by have h := hadd 0 0 le_rfl le_rfl (by linarith); simpa using h
  intro t ht
  by_cases ht0 : t=0
  · simp [ht0,h0]
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let n : ℕ := ⌊δ/t⌋₊
  have hfloor : (n:ℝ) ≤ δ/t := Nat.floor_le (div_nonneg hδ.le ht.1)
  have hupper : δ/t < (n:ℝ)+1 := Nat.lt_floor_add_one (δ/t)
  have hnt : (n:ℝ)*t ≤ δ := (le_div_iff₀ htp).mp hfloor
  have hn1 : (1:ℝ) ≤ n := by
    have hratio : (1:ℝ) ≤ δ/t := (le_div_iff₀ htp).mpr (by simpa using ht.2)
    have hn : 1 ≤ n := by
      by_contra h
      have hn0 : n=0 := by omega
      rw [hn0] at hupper
      norm_num at hupper
      linarith
    exact_mod_cast hn
  have hδnt : δ ≤ 2*(n:ℝ)*t := by
    have h := (div_lt_iff₀ htp).mp hupper
    nlinarith
  have hng : (n:ℝ)*g t ≤ g δ := by
    rw [←local_additive_nat g δ h0 hadd t ht.1 n hnt]
    exact local_additive_monotone g δ hnonneg hadd (mul_nonneg (Nat.cast_nonneg _) ht.1) hnt le_rfl
  have hgt := hnonneg t ht
  have hbound : g t*δ ≤ 2*g δ*t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hδnt) hgt,
      mul_nonneg ht.1 (sub_nonneg.mpr hng)]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hδ).mpr hbound

end Equivariant
