import DLP
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I]

def rankW (p : I → ℕ) (i : I) := (univ.filter fun j => p j ≤ p i).card

theorem destination (p w : I → ℕ) (s : I → ℝ) (K : ℝ) (hk : 1 ≤ K)
    (pw : ∀ i, p i ≤ w i)
    (step : ∀ i, p i < w i → ∃ j, w i ≤ p j ∧ 0 < |s j| ∧ |s i| ≤ K * |s j|)
    (i : I) (hi : p i < w i) :
    ∃ j, w i ≤ p j ∧ p j = w j ∧ 0 < |s j| ∧
      |s i| ≤ (K+1)^(Fintype.card I+1) * |s j| := by
  obtain ⟨u,hu,pu,bu⟩ := step i hi
  let A := univ.filter fun j => w i ≤ p j
  let f := fun j => (K+1)^(rankW p j) * |s j|
  have um : u ∈ A := mem_filter.mpr ⟨mem_univ _,hu⟩
  obtain ⟨j,hj,mx⟩ := exists_max_image A f ⟨u,um⟩
  have h : w i ≤ p j := (mem_filter.mp hj).2
  have kp : 1 ≤ K+1 := by linarith
  have pos : 0 < K+1 := by linarith
  have lu : |s u| ≤ f j := (le_mul_of_one_le_left pu.le (one_le_pow₀ kp)).trans (mx u um)
  have pj : 0 < |s j| := pos_of_mul_pos_right (pu.trans_le lu) (by positivity : 0 ≤ (K+1)^rankW p j)
  refine ⟨j,h,?_,pj,?_⟩
  · by_contra ne
    obtain ⟨k,hk',pk,bk⟩ := step j (lt_of_le_of_ne (pw j) ne)
    have lt := (lt_of_le_of_ne (pw j) ne).trans_le hk'
    have a : rankW p j < rankW p k := by
      apply card_lt_card
      refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hz).2).trans lt.le⟩,?_⟩
      intro sub
      exact lt.not_ge (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ k,le_rfl⟩))).2
    apply (mx k (mem_filter.mpr ⟨mem_univ _,h.trans lt.le⟩)).not_gt
    calc
      f j < (K+1)^rankW p j * ((K+1)*|s k|) :=
        mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
      _ = (K+1)^(rankW p j+1) * |s k| := by rw [pow_succ,mul_assoc]
      _ ≤ f k := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ kp a) pk.le
  · have r : rankW p j ≤ Fintype.card I := card_le_univ _
    rw [pow_succ',mul_assoc]
    exact bu.trans (mul_le_mul (by linarith : K ≤ K+1)
      (lu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ kp r) pj.le)) pu.le pos.le)
end Sector
