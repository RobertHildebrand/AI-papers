import Multipliers
import GeometricOverlap
import Classification
open MeasureTheory Set
namespace JointCuts
noncomputable section
set_option maxHeartbeats 1600000

def overlapSq (a b : ℝ) := 4*a*b/(a+b)^2

theorem overlapSq_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ overlapSq a b := by unfold overlapSq; positivity

theorem overlapSq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    overlapSq a b ≤ 1 := by
  apply (div_le_one (by positivity : 0 < (a+b)^2)).mpr
  nlinarith [sq_nonneg (a-b)]

theorem overlapSq_two {a b : ℝ} (ha : 0 < a) (hb : 2*a ≤ b) :
    overlapSq a b ≤ 8/9 := by
  have : 0 < b := by linarith
  apply (div_le_iff₀ (by positivity : 0 < (a+b)^2)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2*b-a by linarith)]

theorem overlapSq_small {a b t : ℝ} (ha : 1/2 ≤ a) (hb : 0 < b)
    (ht : 59*b ≤ t) : overlapSq a b ≤ 4*t/(29+t) := by
  have ht' : 0 < t := by linarith
  have hp : 0 < a+b := by linarith
  calc
    overlapSq a b ≤ 4*b/(a+b) := by
      unfold overlapSq
      rw [div_le_div_iff₀ (by positivity) hp]
      nlinarith [mul_nonneg (sq_nonneg b) hp.le]
    _ ≤ 4*t/(29+t) := by
      rw [div_le_div_iff₀ hp (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right ha ht'.le]

theorem overlap_square_bound {d : ℕ} (a b : Fin d → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    volume.real (cutRegion a ∩ cutRegion b) ^ 2 ≤
      volume.real (cutRegion a) * volume.real (cutRegion b) *
        ∏ i, overlapSq (a i) (b i) := by
  let c := fun i => (a i + b i)/2
  have hc (i) : 0 < c i := half_pos (add_pos (ha i) (hb i))
  have hf : volume (cutRegion c) ≠ ⊤ := by
    have hpos : 0 < volume.real (cutRegion c) := by
      rw [simplex_volume _ c hc]
      exact one_div_pos.mpr (mul_pos (by positivity) (Finset.prod_pos (fun i _ => hc i)))
    intro ht
    simp [measureReal_def, ht] at hpos
  apply (pow_le_pow_left₀ measureReal_nonneg
    (measureReal_mono (intersection_subset_average a b) hf) 2).trans
  have e (i) : overlapSq (a i) (b i) = a i * b i / c i ^ 2 := by
    unfold overlapSq c
    rw [div_pow, div_div_eq_mul_div]
    ring
  rw [simplex_volume _ c hc, simplex_volume _ a ha, simplex_volume _ b hb]
  have pa := Finset.prod_pos (s := Finset.univ) (fun i _ => ha i)
  have pb := Finset.prod_pos (s := Finset.univ) (fun i _ => hb i)
  have pc := Finset.prod_pos (s := Finset.univ) (fun i _ => hc i)
  simp only [e, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  field_simp
  <;> norm_num

def firstRow (d : ℕ) (i : Fin d) : ℝ := ((i.val+1 : ℕ) : ℝ)/(d : ℝ)

theorem second_entry (n : ℕ) (i : Fin (n+1)) :
    multiplierCut n 1 i = rampAt n 1 ((2*(i.val+1)) % (n+1+1)) := by
  unfold multiplierCut residue
  rw [← Nat.cast_mul, ZMod.val_natCast]

theorem first_half (n : ℕ) (hn : 59 ≤ n) (i : Fin (n+1)) (hi : i.val < 29) :
    2 * firstRow (n+1) i ≤ multiplierCut n 1 i := by
  have ht : 2*(i.val+1) ≤ n := by omega
  rw [second_entry, Nat.mod_eq_of_lt (by omega), rampAt, ite_eq_left ht]
  unfold firstRow
  push_cast
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hn' (by linarith)

theorem wrap_entry (n : ℕ) (hn : 59 ≤ n) (odd : Odd n) (j : ℕ) (hj : j ≤ 2) :
    let i : Fin (n+1) := ⟨n/2+1+j,by omega⟩
    1/2 ≤ firstRow (n+1) i ∧ 59 * multiplierCut n 1 i ≤ (2*(j:ℝ)+1) := by
  obtain ⟨k,hk⟩ := odd
  dsimp only
  constructor
  · unfold firstRow
    apply (le_div_iff₀ (by positivity)).mpr
    push_cast
    have h : n+1 ≤ 2*(n/2+1+j+1) := by omega
    have h' : (n:ℝ)+1 ≤ 2*((↑(n/2) : ℝ)+1+j+1) := by exact_mod_cast h
    linarith
  · rw [second_entry]
    have he : 2*(n/2+1+j+1) % (n+1+1) = 2*j+1 := by
      rw [show 2*(n/2+1+j+1) = 2*j+1+(n+1+1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [he,rampAt, ite_eq_left (by omega)]
    push_cast
    have h : (59:ℝ) ≤ n := by exact_mod_cast hn
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < (n:ℝ))]
    nlinarith
end
end JointCuts
