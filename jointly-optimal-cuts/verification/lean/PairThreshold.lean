import PairGain
import OptimalStep
import Shear
open MeasureTheory Set
namespace JointCuts
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem firstRow_pos {d : ℕ} (i : Fin d) : 0 < firstRow d i := by
  have : 0 < d := Nat.zero_lt_of_lt i.isLt
  unfold firstRow
  positivity

/-- Only 29 initial entries and three entries after the wrap are needed. -/
theorem pair_product_small (n : ℕ) (hn : 59 ≤ n) [Fact (n+1+1).Prime] :
    (∏ i, overlapSq (firstRow (n+1) i) (multiplierCut n 1 i)) ≤ (7/200:ℝ)^2 := by
  have odd : Odd n := by
    obtain ⟨k,hk⟩ := (Fact.out : (n+1+1).Prime).odd_of_ne_two (by omega)
    exact ⟨k-1,by omega⟩
  let f := fun i => overlapSq (firstRow (n+1) i) (multiplierCut n 1 i)
  have hb := (multiplier_product n 1 (by omega)).1
  have hf (i) : 0 ≤ f i := overlapSq_nonneg (firstRow_pos i) (hb i)
  let p : Fin (n+1) := ⟨n/2+1,by omega⟩
  let q : Fin (n+1) := ⟨n/2+1+1,by omega⟩
  let r : Fin (n+1) := ⟨n/2+1+2,by omega⟩
  have hp : f p ≤ 4*1/(29+1) := by
    have a := wrap_entry n hn odd 0 (by decide)
    apply overlapSq_small a.1 (hb p)
    simpa using a.2
  have hq : f q ≤ 4*3/(29+3) := by
    have a := wrap_entry n hn odd 1 (by decide)
    apply overlapSq_small a.1 (hb q)
    norm_num at a
    exact a.2
  have hr : f r ≤ 4*5/(29+5) := by
    have a := wrap_entry n hn odd 2 (by decide)
    apply overlapSq_small a.1 (hb r)
    norm_num at a
    exact a.2
  let s := (((Finset.univ : Finset (Fin (n+1))).erase p).erase q).erase r
  let emb : Fin 29 ↪ Fin (n+1) := Fin.castLEEmb (by omega)
  let t := Finset.univ.map emb
  have low (i) (hi : i ∈ t) : i.val < 29 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.isLt
  have sub : t ⊆ s := by
    intro i hi
    have := low i hi
    simp only [s,Finset.mem_erase,Finset.mem_univ]
    refine ⟨?_,?_,?_,trivial⟩
    · intro e
      rw [e] at this
      change n/2+1+2 < 29 at this
      omega
    · intro e
      rw [e] at this
      change n/2+1+1 < 29 at this
      omega
    · intro e
      rw [e] at this
      change n/2+1 < 29 at this
      omega
  have small := product_overlap_bound s t sub f (8/9) (fun i _ => hf i)
    (fun i _ => overlapSq_one (firstRow_pos i) (hb i))
    (fun i hi => overlapSq_two (firstRow_pos i) (first_half n hn i (low i hi)))
  rw [show t.card = 29 by simp [t]] at small
  have eq : (∏ i, f i) = (∏ i ∈ s, f i)*f r*f q*f p := by
    unfold s
    rw [Finset.prod_erase_mul ((Finset.univ.erase p).erase q) f (a := r) (by simp [p,q,r] <;> omega),
      Finset.prod_erase_mul (Finset.univ.erase p) f (a := q) (by simp [p,q] <;> omega),
      Finset.prod_erase_mul Finset.univ f (Finset.mem_univ p)]
  change (∏ i, f i) ≤ _
  rw [eq]
  have hu := mul_le_mul small hr (hf r) (by positivity)
  have hv := mul_le_mul hu hq (hf q) (by positivity)
  exact (mul_le_mul hv hp (hf p) (by positivity)).trans (by norm_num)

theorem second_ratio_lower (n : ℕ) (hn : 0 < n) [Fact (n+1+1).Prime] :
    147/200 < volume.real (cutRegion (multiplierCut n 1)) /
      volume.real (cutRegion (firstRow (n+1))) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have exp : (1 + 1/(n:ℝ))^n < 400/147 := by
    have h := Real.add_one_le_exp (1/(n:ℝ))
    rw [add_comm] at h
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) h n)
    rw [← Real.exp_nat_mul, mul_one_div_cancel (ne_of_gt hn')]
    linarith [Real.exp_one_lt_d9]
  have f := multiplier_volume n 1 hn
  rw [show firstRow (n+1) = (fun i : Fin (n+1) => ((i.val+1 : ℕ) : ℝ)/((n:ℝ)+1)) by
    funext i; simp [firstRow]]
  simp only [Nat.cast_one] at f
  rw [f]
  have nf : 0 < (n.factorial : ℝ) := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, Nat.factorial_one,
    Nat.cast_one,pow_one]
  rw [show 1+1/(n:ℝ) = (n+1)/(n:ℝ) by field_simp, div_pow] at exp
  rw [div_lt_iff₀ (by positivity)] at exp
  field_simp
  <;> nlinarith

theorem second_ratio_upper (n : ℕ) (hn : 0 < n) [Fact (n+1+1).Prime] :
    volume.real (cutRegion (multiplierCut n 1)) /
      volume.real (cutRegion (firstRow (n+1))) ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have exp : 2 ≤ (1 + 1/(n:ℝ))^n := by
    have h := one_add_mul_le_pow (show -2 ≤ 1/(n:ℝ) by linarith [show 0 < 1/(n:ℝ) by positivity]) n
    rw [mul_one_div_cancel (ne_of_gt hn')] at h
    linarith
  have f := multiplier_volume n 1 hn
  rw [show firstRow (n+1) = (fun i : Fin (n+1) => ((i.val+1 : ℕ) : ℝ)/((n:ℝ)+1)) by
    funext i; simp [firstRow]]
  simp only [Nat.cast_one] at f
  rw [f]
  have nf : 0 < (n.factorial : ℝ) := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, Nat.factorial_one,
    Nat.cast_one,pow_one]
  rw [show 1+1/(n:ℝ) = (n+1)/(n:ℝ) by field_simp, div_pow] at exp
  rw [le_div_iff₀ (by positivity)] at exp
  field_simp
  <;> nlinarith

def firstVolume (d : ℕ) := volume.real (cutRegion (firstRow d))

theorem firstVolume_pos (d : ℕ) : 0 < firstVolume d := by
  unfold firstVolume
  rw [simplex_volume _ _ firstRow_pos]
  exact one_div_pos.mpr (mul_pos (by positivity) (Finset.prod_pos (fun i _ => firstRow_pos i)))

theorem pair_intersection_small (n : ℕ) (hn : 59 ≤ n) [Fact (n+1+1).Prime] :
    volume.real (cutRegion (firstRow (n+1)) ∩ cutRegion (multiplierCut n 1)) ≤
      (7/200) * firstVolume (n+1) := by
  have hg := firstVolume_pos (n+1)
  have hh := (div_le_one hg).mp (second_ratio_upper n (by omega))
  have hb := (multiplier_product n 1 (by omega)).1
  apply (sq_le_sq₀ measureReal_nonneg (by positivity)).mp
  apply (overlap_square_bound _ _ firstRow_pos hb).trans
  have hnn : 0 ≤ volume.real (cutRegion (multiplierCut n 1)) := measureReal_nonneg
  apply (mul_le_mul_of_nonneg_left (pair_product_small n hn) (mul_nonneg hg.le hnn)).trans
  rw [mul_pow,mul_comm ((7/200:ℝ)^2),sq (firstVolume _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hg.le) (sq_nonneg _)

/-- Gain of the second cut for every prime q=n+2 at least 61. -/
theorem second_cut_gain (n : ℕ) (hn : 59 ≤ n) [Fact (n+1+1).Prime] :
    7/10 * firstVolume (n+1) <
      volume.real (cutRegion (multiplierCut n 1) \ cutRegion (firstRow (n+1))) := by
  have hh := (lt_div_iff₀ (firstVolume_pos (n+1))).mp (second_ratio_lower n (by omega))
  have hi := pair_intersection_small n hn
  have hp := (multiplier_product n 1 (by omega)).1
  have hf : volume (cutRegion (multiplierCut n 1)) ≠ ⊤ :=
    measure_ne_top_of_subset (subset_iUnion (fun _ : Fin 1 => cutRegion (multiplierCut n 1)) 0)
      (positive_union_finite (fun _ : Fin 1 => multiplierCut n 1) (fun _ => hp))
  have eq := measureReal_sdiff_add_inter (cutRegion_measurable _ (firstRow (n+1))) hf
  rw [inter_comm] at eq
  linarith
end
end JointCuts
