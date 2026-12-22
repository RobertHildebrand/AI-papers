import RegionCount
open Finset
namespace Grid
/-- Exponents in descending order, with a fixed constant represented by zero. -/
def powerCut (l : List ℕ) (r : ℕ) : ℚ :=
  (l.sum:ℚ) - 2*((l.take r).sum:ℚ)/(r+1)
def powerRow (l : List ℕ) (mw whole sharp : ℚ) (best : ℕ) : Prop :=
  (l.sum:ℚ) - (l.headD 0:ℚ) = mw ∧ powerCut l l.length = whole ∧
  1 ≤ best ∧ best ≤ l.length ∧ powerCut l best = sharp ∧
  ∀ i ∈ List.range l.length, sharp ≤ powerCut l (i+1)
instance (l : List ℕ) (m u f : ℚ) (r : ℕ) : Decidable (powerRow l m u f r) := by
  unfold powerRow; infer_instance
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem table_orders :
    powerRow [1,1] 1 (2/3) (2/3) 2 ∧
    powerRow [1,1,1] 2 (3/2) (3/2) 3 ∧
    powerRow [1,1,0] 1 1 (2/3) 2 ∧
    powerRow [2,2,1] 3 (5/2) (7/3) 2 ∧
    powerRow [3,1,1] 2 (5/2) 2 1 ∧
    powerRow [1,1,1,0,0] 2 2 (3/2) 3 := by norm_num [powerRow,powerCut,List.range_succ,List.take]

theorem five_costs :
    (List.map (powerCut [2,2,1]) [1,2,3]) = [3,7/3,5/2] := by norm_num [powerCut,List.take]

theorem diagram (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    min (a+2-2*1/(1+1)) (min (a+2-2*2/(2+1)) (a+2-2*(a+2)/(3+1))) =
    (if a ≤ 2/3 then a+2/3 else 1+a/2) ∧
    (a+2/3 = 1+a/2 ↔ a = 2/3) ∧ 1 ≤ 2+a ∧ a ≤ 1 := by
  refine ⟨?_,by constructor <;> intro h <;> linarith,by linarith,hb⟩
  split
  · rw [min_eq_left (a:=a+2-2*2/(2+1)) (by linarith),min_eq_right (by linarith)]
    ring
  · rw [min_eq_right (a:=a+2-2*2/(2+1)) (by linarith),min_eq_right (by linarith)]
    ring

theorem parabola (x y : ℕ) (h : x ≠ y) :
    (2:ℝ)*x*y - (y:ℝ)^2 < 2*x*x - (x:ℝ)^2 := by
  have he : (x:ℝ) ≠ (y:ℝ) := by exact_mod_cast h
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr he)]

theorem parabola_box (N H x : ℕ) (hx : x < N) (h : N^2 ≤ H) : x^2 < H :=
  (Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)).trans_le h

theorem one_block {K : ℕ} : Full K [1] := by
  apply extend (by intro y h; simp at h; subst y; exact Digit.zero) (by decide)
  simp

theorem two_block (N : ℕ) (h : 2 ≤ N) : Full (N-1) [N,1] := by
  apply extend one_block (by omega)
  simp; omega

theorem five_width (N : ℕ) (h : 2 ≤ N) :
    (N-1)*(N+1)+1 = N^2 ∧ width (N-1) (N+1) = 2 ∧ width (N-1) 1 = 1 := by
  have e : (N-1)*(N+1)+1 = N^2 := by
    have z : N-1+1 = N := by omega
    nlinarith
  have z : N-1+1 = N := by omega
  have a := width_min (show 0 < N-1 by omega) (N+1)
  have b := width_min (show 0 < N-1 by omega) 1
  have h1 := a 1
  have h2 := a 2
  have h3 := b 0
  have h4 := b 1
  rw [z,pow_one,e] at h1
  rw [z,e] at h2
  simp only [mul_one,z,pow_one,pow_zero] at h3 h4
  have w : N < N^2 := by nlinarith
  omega
end Grid
