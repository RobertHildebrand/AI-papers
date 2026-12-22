import Sharp
noncomputable section
namespace Grid
set_option maxHeartbeats 800000
def expo (k : ℝ) := (k-1)/(k+1)
def gainPow (W r : ℝ) := W ^ (2/(r+1))

theorem base_gain {H W r k : ℝ} (hh : 1 ≤ H) (hw : 0 ≤ W)
    (hr : 1 ≤ r) (hrk : r ≤ k) (hb : W ≤ H^r) :
    gainPow W r ≤ H * H ^ expo k := by
  have hp : 0 < H := by linarith
  have hk : 1 ≤ k := hr.trans hrk
  refine le_trans (Real.rpow_le_rpow hw hb (by positivity : 0 ≤ 2/(r+1))) ?_
  rw [← Real.rpow_mul hp.le,mul_comm H (H ^ expo k)]
  rw [← Real.rpow_add_one hp.ne',expo]
  apply Real.rpow_le_rpow_of_exponent_le hh
  field_simp
  linarith

theorem large_exp {k d r : ℝ} (hk : 1 ≤ k) (hd : d ≤ 2*k) (hr : k+1 ≤ r)
    (hrd : r ≤ d) :
    r*(2/(r+1)-2/(d+1)) ≤ expo k := by
  have u := sub_nonneg.mpr hd
  have v := sub_nonneg.mpr hr
  have hp : 0 < r := by linarith
  have hdp : 0 < d := by linarith
  unfold expo
  field_simp
  have h : 0 ≤ k*(k-1) + (2*k-d)*(k^2 + k*(r-(k+1)) + 3*k + 3*(r-(k+1)) + 4)
      + (r-(k+1))*(2*k^2 + 2*k*(r-(k+1)) + 3*k + 2*(r-(k+1)) + 3) := by
    have h0 := sub_nonneg.mpr hk
    positivity
  linarith

theorem combined_gain {H V W r k d : ℝ} (hh : 1 ≤ H) (hw : 0 < W)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hd : d ≤ 2*k) (hrd : r ≤ d)
    (split : r ≤ k ∨ k+1 ≤ r) (hb : W ≤ H^r) (hv : W ≤ V) :
    gainPow W r ≤ max H (gainPow V d) * H ^ expo k := by
  have hp : 0 < H := by linarith
  have hd' : 0 < d := by linarith
  rcases split with h|h
  · exact (base_gain hh hw.le hr h hb).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  unfold gainPow
  have he : 0 ≤ 2/(r+1)-2/(d+1) := by
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have b := Real.rpow_le_rpow hw.le hb he
  rw [← Real.rpow_mul hp.le,Real.rpow_sub hw] at b
  have z := (div_le_iff₀ (Real.rpow_pos_of_pos hw (2/(d+1)))).mp
    (b.trans (Real.rpow_le_rpow_of_exponent_le hh (large_exp hk hd h hrd)))
  rw [mul_comm] at z
  exact z.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw.le hv (by positivity))
    (by positivity))

theorem attain {H k : ℝ} (hh : 1 ≤ H) (hk : 1 ≤ k) :
    gainPow (H^k) k = H * H ^ expo k := by
  have hp : 0 < H := by linarith
  rw [gainPow,← Real.rpow_mul hp.le,mul_comm H (H ^ expo k),← Real.rpow_add_one hp.ne',expo]
  congr 1
  field_simp
  ring

theorem attain_combined {H B k d : ℝ} (hh : 1 ≤ H) (hb : 1 ≤ B)
    (hk : 1 ≤ k) (hd : 2*k ≤ d+1) :
    max H (gainPow (B*H^k) d) * H ^ expo k ≤ gainPow B d * gainPow (H^k) k := by
  have hp : 0 < H := by linarith
  have bp : 0 < B := by linarith
  have dp : 0 < d := by linarith
  rw [attain hh hk,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold gainPow
  apply max_le
  · exact le_mul_of_one_le_left hp.le (Real.one_le_rpow hb (by positivity))
  rw [Real.mul_rpow bp.le (by positivity),← Real.rpow_mul hp.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_self_of_one_le hh
  field_simp
  linarith
end Grid
