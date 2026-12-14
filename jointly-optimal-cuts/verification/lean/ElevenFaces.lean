import ElevenBase
import ElevenVolumes
open Set
namespace JointCuts
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem cuts11_data_0 :
    cuts11 0 = row11 (1/10) (1/5) (3/10) (2/5) ∧ ∀ i, 0 ≤ slack11 (1/10) (1/5) (3/10) (2/5) i := by
  constructor
  · funext i
    fin_cases i
    · change ((1/10 : ℚ) : ℝ) = (1/10); norm_num
    · change ((1/5 : ℚ) : ℝ) = (1/5); norm_num
    · change ((3/10 : ℚ) : ℝ) = (3/10); norm_num
    · change ((2/5 : ℚ) : ℝ) = (2/5); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((3/5 : ℚ) : ℝ) = (1-(2/5)); norm_num
    · change ((7/10 : ℚ) : ℝ) = (1-(3/10)); norm_num
    · change ((4/5 : ℚ) : ℝ) = (1-(1/5)); norm_num
    · change ((9/10 : ℚ) : ℝ) = (1-(1/10)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_1 :
    cuts11 1 = row11 (2/9) (4/9) (2/3) (5/18) ∧ ∀ i, 0 ≤ slack11 (2/9) (4/9) (2/3) (5/18) i := by
  constructor
  · funext i
    fin_cases i
    · change ((2/9 : ℚ) : ℝ) = (2/9); norm_num
    · change ((4/9 : ℚ) : ℝ) = (4/9); norm_num
    · change ((2/3 : ℚ) : ℝ) = (2/3); norm_num
    · change ((5/18 : ℚ) : ℝ) = (5/18); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((13/18 : ℚ) : ℝ) = (1-(5/18)); norm_num
    · change ((1/3 : ℚ) : ℝ) = (1-(2/3)); norm_num
    · change ((5/9 : ℚ) : ℝ) = (1-(4/9)); norm_num
    · change ((7/9 : ℚ) : ℝ) = (1-(2/9)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_2 :
    cuts11 2 = row11 (2/9) (4/9) (2/3) (8/9) ∧ ∀ i, 0 ≤ slack11 (2/9) (4/9) (2/3) (8/9) i := by
  constructor
  · funext i
    fin_cases i
    · change ((2/9 : ℚ) : ℝ) = (2/9); norm_num
    · change ((4/9 : ℚ) : ℝ) = (4/9); norm_num
    · change ((2/3 : ℚ) : ℝ) = (2/3); norm_num
    · change ((8/9 : ℚ) : ℝ) = (8/9); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((1/9 : ℚ) : ℝ) = (1-(8/9)); norm_num
    · change ((1/3 : ℚ) : ℝ) = (1-(2/3)); norm_num
    · change ((5/9 : ℚ) : ℝ) = (1-(4/9)); norm_num
    · change ((7/9 : ℚ) : ℝ) = (1-(2/9)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_3 :
    cuts11 3 = row11 (3/8) (3/4) (5/24) (7/12) ∧ ∀ i, 0 ≤ slack11 (3/8) (3/4) (5/24) (7/12) i := by
  constructor
  · funext i
    fin_cases i
    · change ((3/8 : ℚ) : ℝ) = (3/8); norm_num
    · change ((3/4 : ℚ) : ℝ) = (3/4); norm_num
    · change ((5/24 : ℚ) : ℝ) = (5/24); norm_num
    · change ((7/12 : ℚ) : ℝ) = (7/12); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((5/12 : ℚ) : ℝ) = (1-(7/12)); norm_num
    · change ((19/24 : ℚ) : ℝ) = (1-(5/24)); norm_num
    · change ((1/4 : ℚ) : ℝ) = (1-(3/4)); norm_num
    · change ((5/8 : ℚ) : ℝ) = (1-(3/8)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_4 :
    cuts11 4 = row11 (3/8) (3/4) (7/16) (1/8) ∧ ∀ i, 0 ≤ slack11 (3/8) (3/4) (7/16) (1/8) i := by
  constructor
  · funext i
    fin_cases i
    · change ((3/8 : ℚ) : ℝ) = (3/8); norm_num
    · change ((3/4 : ℚ) : ℝ) = (3/4); norm_num
    · change ((7/16 : ℚ) : ℝ) = (7/16); norm_num
    · change ((1/8 : ℚ) : ℝ) = (1/8); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((7/8 : ℚ) : ℝ) = (1-(1/8)); norm_num
    · change ((9/16 : ℚ) : ℝ) = (1-(7/16)); norm_num
    · change ((1/4 : ℚ) : ℝ) = (1-(3/4)); norm_num
    · change ((5/8 : ℚ) : ℝ) = (1-(3/8)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_5 :
    cuts11 5 = row11 (3/8) (3/4) (7/16) (13/16) ∧ ∀ i, 0 ≤ slack11 (3/8) (3/4) (7/16) (13/16) i := by
  constructor
  · funext i
    fin_cases i
    · change ((3/8 : ℚ) : ℝ) = (3/8); norm_num
    · change ((3/4 : ℚ) : ℝ) = (3/4); norm_num
    · change ((7/16 : ℚ) : ℝ) = (7/16); norm_num
    · change ((13/16 : ℚ) : ℝ) = (13/16); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((3/16 : ℚ) : ℝ) = (1-(13/16)); norm_num
    · change ((9/16 : ℚ) : ℝ) = (1-(7/16)); norm_num
    · change ((1/4 : ℚ) : ℝ) = (1-(3/4)); norm_num
    · change ((5/8 : ℚ) : ℝ) = (1-(3/8)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_6 :
    cuts11 6 = row11 (3/8) (3/4) (2/3) (1/8) ∧ ∀ i, 0 ≤ slack11 (3/8) (3/4) (2/3) (1/8) i := by
  constructor
  · funext i
    fin_cases i
    · change ((3/8 : ℚ) : ℝ) = (3/8); norm_num
    · change ((3/4 : ℚ) : ℝ) = (3/4); norm_num
    · change ((2/3 : ℚ) : ℝ) = (2/3); norm_num
    · change ((1/8 : ℚ) : ℝ) = (1/8); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((7/8 : ℚ) : ℝ) = (1-(1/8)); norm_num
    · change ((1/3 : ℚ) : ℝ) = (1-(2/3)); norm_num
    · change ((1/4 : ℚ) : ℝ) = (1-(3/4)); norm_num
    · change ((5/8 : ℚ) : ℝ) = (1-(3/8)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_7 :
    cuts11 7 = row11 (3/8) (3/4) (2/3) (7/12) ∧ ∀ i, 0 ≤ slack11 (3/8) (3/4) (2/3) (7/12) i := by
  constructor
  · funext i
    fin_cases i
    · change ((3/8 : ℚ) : ℝ) = (3/8); norm_num
    · change ((3/4 : ℚ) : ℝ) = (3/4); norm_num
    · change ((2/3 : ℚ) : ℝ) = (2/3); norm_num
    · change ((7/12 : ℚ) : ℝ) = (7/12); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((5/12 : ℚ) : ℝ) = (1-(7/12)); norm_num
    · change ((1/3 : ℚ) : ℝ) = (1-(2/3)); norm_num
    · change ((1/4 : ℚ) : ℝ) = (1-(3/4)); norm_num
    · change ((5/8 : ℚ) : ℝ) = (1-(3/8)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_8 :
    cuts11 8 = row11 (7/15) (1/5) (2/3) (2/5) ∧ ∀ i, 0 ≤ slack11 (7/15) (1/5) (2/3) (2/5) i := by
  constructor
  · funext i
    fin_cases i
    · change ((7/15 : ℚ) : ℝ) = (7/15); norm_num
    · change ((1/5 : ℚ) : ℝ) = (1/5); norm_num
    · change ((2/3 : ℚ) : ℝ) = (2/3); norm_num
    · change ((2/5 : ℚ) : ℝ) = (2/5); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((3/5 : ℚ) : ℝ) = (1-(2/5)); norm_num
    · change ((1/3 : ℚ) : ℝ) = (1-(2/3)); norm_num
    · change ((4/5 : ℚ) : ℝ) = (1-(1/5)); norm_num
    · change ((8/15 : ℚ) : ℝ) = (1-(7/15)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_9 :
    cuts11 9 = row11 (4/7) (5/14) (1/7) (5/7) ∧ ∀ i, 0 ≤ slack11 (4/7) (5/14) (1/7) (5/7) i := by
  constructor
  · funext i
    fin_cases i
    · change ((4/7 : ℚ) : ℝ) = (4/7); norm_num
    · change ((5/14 : ℚ) : ℝ) = (5/14); norm_num
    · change ((1/7 : ℚ) : ℝ) = (1/7); norm_num
    · change ((5/7 : ℚ) : ℝ) = (5/7); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((2/7 : ℚ) : ℝ) = (1-(5/7)); norm_num
    · change ((6/7 : ℚ) : ℝ) = (1-(1/7)); norm_num
    · change ((9/14 : ℚ) : ℝ) = (1-(5/14)); norm_num
    · change ((3/7 : ℚ) : ℝ) = (1-(4/7)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_10 :
    cuts11 10 = row11 (4/7) (3/4) (1/7) (5/7) ∧ ∀ i, 0 ≤ slack11 (4/7) (3/4) (1/7) (5/7) i := by
  constructor
  · funext i
    fin_cases i
    · change ((4/7 : ℚ) : ℝ) = (4/7); norm_num
    · change ((3/4 : ℚ) : ℝ) = (3/4); norm_num
    · change ((1/7 : ℚ) : ℝ) = (1/7); norm_num
    · change ((5/7 : ℚ) : ℝ) = (5/7); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((2/7 : ℚ) : ℝ) = (1-(5/7)); norm_num
    · change ((6/7 : ℚ) : ℝ) = (1-(1/7)); norm_num
    · change ((1/4 : ℚ) : ℝ) = (1-(3/4)); norm_num
    · change ((3/7 : ℚ) : ℝ) = (1-(4/7)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_11 :
    cuts11 11 = row11 (13/20) (1/5) (3/10) (2/5) ∧ ∀ i, 0 ≤ slack11 (13/20) (1/5) (3/10) (2/5) i := by
  constructor
  · funext i
    fin_cases i
    · change ((13/20 : ℚ) : ℝ) = (13/20); norm_num
    · change ((1/5 : ℚ) : ℝ) = (1/5); norm_num
    · change ((3/10 : ℚ) : ℝ) = (3/10); norm_num
    · change ((2/5 : ℚ) : ℝ) = (2/5); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((3/5 : ℚ) : ℝ) = (1-(2/5)); norm_num
    · change ((7/10 : ℚ) : ℝ) = (1-(3/10)); norm_num
    · change ((4/5 : ℚ) : ℝ) = (1-(1/5)); norm_num
    · change ((7/20 : ℚ) : ℝ) = (1-(13/20)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_12 :
    cuts11 12 = row11 (13/20) (3/4) (3/10) (2/5) ∧ ∀ i, 0 ≤ slack11 (13/20) (3/4) (3/10) (2/5) i := by
  constructor
  · funext i
    fin_cases i
    · change ((13/20 : ℚ) : ℝ) = (13/20); norm_num
    · change ((3/4 : ℚ) : ℝ) = (3/4); norm_num
    · change ((3/10 : ℚ) : ℝ) = (3/10); norm_num
    · change ((2/5 : ℚ) : ℝ) = (2/5); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((3/5 : ℚ) : ℝ) = (1-(2/5)); norm_num
    · change ((7/10 : ℚ) : ℝ) = (1-(3/10)); norm_num
    · change ((1/4 : ℚ) : ℝ) = (1-(3/4)); norm_num
    · change ((7/20 : ℚ) : ℝ) = (1-(13/20)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_13 :
    cuts11 13 = row11 (9/13) (7/13) (5/13) (3/13) ∧ ∀ i, 0 ≤ slack11 (9/13) (7/13) (5/13) (3/13) i := by
  constructor
  · funext i
    fin_cases i
    · change ((9/13 : ℚ) : ℝ) = (9/13); norm_num
    · change ((7/13 : ℚ) : ℝ) = (7/13); norm_num
    · change ((5/13 : ℚ) : ℝ) = (5/13); norm_num
    · change ((3/13 : ℚ) : ℝ) = (3/13); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((10/13 : ℚ) : ℝ) = (1-(3/13)); norm_num
    · change ((8/13 : ℚ) : ℝ) = (1-(5/13)); norm_num
    · change ((6/13 : ℚ) : ℝ) = (1-(7/13)); norm_num
    · change ((4/13 : ℚ) : ℝ) = (1-(9/13)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_14 :
    cuts11 14 = row11 (5/6) (1/5) (2/3) (2/5) ∧ ∀ i, 0 ≤ slack11 (5/6) (1/5) (2/3) (2/5) i := by
  constructor
  · funext i
    fin_cases i
    · change ((5/6 : ℚ) : ℝ) = (5/6); norm_num
    · change ((1/5 : ℚ) : ℝ) = (1/5); norm_num
    · change ((2/3 : ℚ) : ℝ) = (2/3); norm_num
    · change ((2/5 : ℚ) : ℝ) = (2/5); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((3/5 : ℚ) : ℝ) = (1-(2/5)); norm_num
    · change ((1/3 : ℚ) : ℝ) = (1-(2/3)); norm_num
    · change ((4/5 : ℚ) : ℝ) = (1-(1/5)); norm_num
    · change ((1/6 : ℚ) : ℝ) = (1-(5/6)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_15 :
    cuts11 15 = row11 (5/6) (7/24) (2/3) (7/12) ∧ ∀ i, 0 ≤ slack11 (5/6) (7/24) (2/3) (7/12) i := by
  constructor
  · funext i
    fin_cases i
    · change ((5/6 : ℚ) : ℝ) = (5/6); norm_num
    · change ((7/24 : ℚ) : ℝ) = (7/24); norm_num
    · change ((2/3 : ℚ) : ℝ) = (2/3); norm_num
    · change ((7/12 : ℚ) : ℝ) = (7/12); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((5/12 : ℚ) : ℝ) = (1-(7/12)); norm_num
    · change ((1/3 : ℚ) : ℝ) = (1-(2/3)); norm_num
    · change ((17/24 : ℚ) : ℝ) = (1-(7/24)); norm_num
    · change ((1/6 : ℚ) : ℝ) = (1-(5/6)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_16 :
    cuts11 16 = row11 (5/6) (4/9) (2/3) (5/18) ∧ ∀ i, 0 ≤ slack11 (5/6) (4/9) (2/3) (5/18) i := by
  constructor
  · funext i
    fin_cases i
    · change ((5/6 : ℚ) : ℝ) = (5/6); norm_num
    · change ((4/9 : ℚ) : ℝ) = (4/9); norm_num
    · change ((2/3 : ℚ) : ℝ) = (2/3); norm_num
    · change ((5/18 : ℚ) : ℝ) = (5/18); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((13/18 : ℚ) : ℝ) = (1-(5/18)); norm_num
    · change ((1/3 : ℚ) : ℝ) = (1-(2/3)); norm_num
    · change ((5/9 : ℚ) : ℝ) = (1-(4/9)); norm_num
    · change ((1/6 : ℚ) : ℝ) = (1-(5/6)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_data_17 :
    cuts11 17 = row11 (5/6) (3/4) (2/3) (7/12) ∧ ∀ i, 0 ≤ slack11 (5/6) (3/4) (2/3) (7/12) i := by
  constructor
  · funext i
    fin_cases i
    · change ((5/6 : ℚ) : ℝ) = (5/6); norm_num
    · change ((3/4 : ℚ) : ℝ) = (3/4); norm_num
    · change ((2/3 : ℚ) : ℝ) = (2/3); norm_num
    · change ((7/12 : ℚ) : ℝ) = (7/12); norm_num
    · change ((1/2 : ℚ) : ℝ) = (1/2); norm_num
    · change ((5/12 : ℚ) : ℝ) = (1-(7/12)); norm_num
    · change ((1/3 : ℚ) : ℝ) = (1-(2/3)); norm_num
    · change ((1/4 : ℚ) : ℝ) = (1-(3/4)); norm_num
    · change ((1/6 : ℚ) : ℝ) = (1-(5/6)); norm_num
    · change ((1 : ℚ) : ℝ) = (1:ℝ); norm_num
  · intro i
    fin_cases i <;> norm_num [slack11]

theorem cuts11_feasible (i : Fin 18) : cuts11 i ∈ groupCuts (10 : ZMod (10+1)) := by
  fin_cases i
  · change cuts11 0 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_0.1]; exact feasible11 cuts11_data_0.2
  · change cuts11 1 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_1.1]; exact feasible11 cuts11_data_1.2
  · change cuts11 2 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_2.1]; exact feasible11 cuts11_data_2.2
  · change cuts11 3 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_3.1]; exact feasible11 cuts11_data_3.2
  · change cuts11 4 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_4.1]; exact feasible11 cuts11_data_4.2
  · change cuts11 5 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_5.1]; exact feasible11 cuts11_data_5.2
  · change cuts11 6 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_6.1]; exact feasible11 cuts11_data_6.2
  · change cuts11 7 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_7.1]; exact feasible11 cuts11_data_7.2
  · change cuts11 8 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_8.1]; exact feasible11 cuts11_data_8.2
  · change cuts11 9 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_9.1]; exact feasible11 cuts11_data_9.2
  · change cuts11 10 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_10.1]; exact feasible11 cuts11_data_10.2
  · change cuts11 11 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_11.1]; exact feasible11 cuts11_data_11.2
  · change cuts11 12 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_12.1]; exact feasible11 cuts11_data_12.2
  · change cuts11 13 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_13.1]; exact feasible11 cuts11_data_13.2
  · change cuts11 14 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_14.1]; exact feasible11 cuts11_data_14.2
  · change cuts11 15 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_15.1]; exact feasible11 cuts11_data_15.2
  · change cuts11 16 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_16.1]; exact feasible11 cuts11_data_16.2
  · change cuts11 17 ∈ groupCuts (10 : ZMod (10+1))
    rw [cuts11_data_17.1]; exact feasible11 cuts11_data_17.2

/-- Every extreme row occurs on the list. Each branch tests a tight facet.
An impossible pattern is excluded by linear arithmetic. -/
theorem extreme11_subset :
    extremePoints ℝ (groupCuts (10 : ZMod (10+1))) ⊆ range cuts11 := by
  intro a he
  obtain ⟨x,y,z,w,rfl,h⟩ := reduce11 he.1
  have h0 : 0 ≤ x + x - y := h 0
  have h1 : 0 ≤ x + y - z := h 1
  have h2 : 0 ≤ x + z - w := h 2
  have h3 : 0 ≤ y + y - w := h 3
  have h4 : 0 ≤ y + w - (1-w) := h 4
  have h5 : 0 ≤ z + z - (1-w) := h 5
  have h6 : 0 ≤ z + (1-x) - x := h 6
  have h7 : 0 ≤ w + (1-y) - x := h 7
  have h8 : 0 ≤ (1/2) + (1-y) - y := h 8
  have h9 : 0 ≤ (1-w) + (1-w) - x := h 9
  have h10 : 0 ≤ (1-w) + (1-z) - y := h 10
  have h11 : 0 ≤ (1-z) + (1-z) - z := h 11
  have v0 (n6 : z + (1-x) - x ≠ 0) (n7 : w + (1-y) - x ≠ 0) (n8 : (1/2) + (1-y) - y ≠ 0) (n9 : (1-w) + (1-w) - x ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) (n11 : (1-z) + (1-z) - z ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨0,?_⟩
    rw [cuts11_data_0.1]
    apply tight11 he h cuts11_data_0.2
    intro i hi
    fin_cases i
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n6 hi).elim
    · exact (n7 hi).elim
    · exact (n8 hi).elim
    · exact (n9 hi).elim
    · exact (n10 hi).elim
    · exact (n11 hi).elim
  have v1 (n2 : x + z - w ≠ 0) (n3 : y + y - w ≠ 0) (n5 : z + z - (1-w) ≠ 0) (n6 : z + (1-x) - x ≠ 0) (n7 : w + (1-y) - x ≠ 0) (n8 : (1/2) + (1-y) - y ≠ 0) (n9 : (1-w) + (1-w) - x ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨1,?_⟩
    rw [cuts11_data_1.1]
    apply tight11 he h cuts11_data_1.2
    intro i hi
    fin_cases i
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n2 hi).elim
    · exact (n3 hi).elim
    · norm_num [slack11]
    · exact (n5 hi).elim
    · exact (n6 hi).elim
    · exact (n7 hi).elim
    · exact (n8 hi).elim
    · exact (n9 hi).elim
    · exact (n10 hi).elim
    · norm_num [slack11]
  have v2 (n4 : y + w - (1-w) ≠ 0) (n5 : z + z - (1-w) ≠ 0) (n6 : z + (1-x) - x ≠ 0) (n7 : w + (1-y) - x ≠ 0) (n8 : (1/2) + (1-y) - y ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨2,?_⟩
    rw [cuts11_data_2.1]
    apply tight11 he h cuts11_data_2.2
    intro i hi
    fin_cases i
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n4 hi).elim
    · exact (n5 hi).elim
    · exact (n6 hi).elim
    · exact (n7 hi).elim
    · exact (n8 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
  have v3 (n1 : x + y - z ≠ 0) (n3 : y + y - w ≠ 0) (n4 : y + w - (1-w) ≠ 0) (n6 : z + (1-x) - x ≠ 0) (n7 : w + (1-y) - x ≠ 0) (n9 : (1-w) + (1-w) - x ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) (n11 : (1-z) + (1-z) - z ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨3,?_⟩
    rw [cuts11_data_3.1]
    apply tight11 he h cuts11_data_3.2
    intro i hi
    fin_cases i
    · norm_num [slack11]
    · exact (n1 hi).elim
    · norm_num [slack11]
    · exact (n3 hi).elim
    · exact (n4 hi).elim
    · norm_num [slack11]
    · exact (n6 hi).elim
    · exact (n7 hi).elim
    · norm_num [slack11]
    · exact (n9 hi).elim
    · exact (n10 hi).elim
    · exact (n11 hi).elim
  have v4 (n1 : x + y - z ≠ 0) (n2 : x + z - w ≠ 0) (n3 : y + y - w ≠ 0) (n6 : z + (1-x) - x ≠ 0) (n9 : (1-w) + (1-w) - x ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) (n11 : (1-z) + (1-z) - z ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨4,?_⟩
    rw [cuts11_data_4.1]
    apply tight11 he h cuts11_data_4.2
    intro i hi
    fin_cases i
    · norm_num [slack11]
    · exact (n1 hi).elim
    · exact (n2 hi).elim
    · exact (n3 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n6 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n9 hi).elim
    · exact (n10 hi).elim
    · exact (n11 hi).elim
  have v5 (n1 : x + y - z ≠ 0) (n3 : y + y - w ≠ 0) (n4 : y + w - (1-w) ≠ 0) (n5 : z + z - (1-w) ≠ 0) (n6 : z + (1-x) - x ≠ 0) (n7 : w + (1-y) - x ≠ 0) (n11 : (1-z) + (1-z) - z ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨5,?_⟩
    rw [cuts11_data_5.1]
    apply tight11 he h cuts11_data_5.2
    intro i hi
    fin_cases i
    · norm_num [slack11]
    · exact (n1 hi).elim
    · norm_num [slack11]
    · exact (n3 hi).elim
    · exact (n4 hi).elim
    · exact (n5 hi).elim
    · exact (n6 hi).elim
    · exact (n7 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n11 hi).elim
  have v6 (n1 : x + y - z ≠ 0) (n2 : x + z - w ≠ 0) (n3 : y + y - w ≠ 0) (n5 : z + z - (1-w) ≠ 0) (n6 : z + (1-x) - x ≠ 0) (n9 : (1-w) + (1-w) - x ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨6,?_⟩
    rw [cuts11_data_6.1]
    apply tight11 he h cuts11_data_6.2
    intro i hi
    fin_cases i
    · norm_num [slack11]
    · exact (n1 hi).elim
    · exact (n2 hi).elim
    · exact (n3 hi).elim
    · norm_num [slack11]
    · exact (n5 hi).elim
    · exact (n6 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n9 hi).elim
    · exact (n10 hi).elim
    · norm_num [slack11]
  have v7 (n1 : x + y - z ≠ 0) (n2 : x + z - w ≠ 0) (n3 : y + y - w ≠ 0) (n4 : y + w - (1-w) ≠ 0) (n5 : z + z - (1-w) ≠ 0) (n6 : z + (1-x) - x ≠ 0) (n7 : w + (1-y) - x ≠ 0) (n9 : (1-w) + (1-w) - x ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨7,?_⟩
    rw [cuts11_data_7.1]
    apply tight11 he h cuts11_data_7.2
    intro i hi
    fin_cases i
    · norm_num [slack11]
    · exact (n1 hi).elim
    · exact (n2 hi).elim
    · exact (n3 hi).elim
    · exact (n4 hi).elim
    · exact (n5 hi).elim
    · exact (n6 hi).elim
    · exact (n7 hi).elim
    · norm_num [slack11]
    · exact (n9 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
  have v8 (n0 : x + x - y ≠ 0) (n2 : x + z - w ≠ 0) (n5 : z + z - (1-w) ≠ 0) (n6 : z + (1-x) - x ≠ 0) (n7 : w + (1-y) - x ≠ 0) (n8 : (1/2) + (1-y) - y ≠ 0) (n9 : (1-w) + (1-w) - x ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨8,?_⟩
    rw [cuts11_data_8.1]
    apply tight11 he h cuts11_data_8.2
    intro i hi
    fin_cases i
    · exact (n0 hi).elim
    · norm_num [slack11]
    · exact (n2 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n5 hi).elim
    · exact (n6 hi).elim
    · exact (n7 hi).elim
    · exact (n8 hi).elim
    · exact (n9 hi).elim
    · exact (n10 hi).elim
    · norm_num [slack11]
  have v9 (n0 : x + x - y ≠ 0) (n1 : x + y - z ≠ 0) (n4 : y + w - (1-w) ≠ 0) (n7 : w + (1-y) - x ≠ 0) (n8 : (1/2) + (1-y) - y ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) (n11 : (1-z) + (1-z) - z ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨9,?_⟩
    rw [cuts11_data_9.1]
    apply tight11 he h cuts11_data_9.2
    intro i hi
    fin_cases i
    · exact (n0 hi).elim
    · exact (n1 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n4 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n7 hi).elim
    · exact (n8 hi).elim
    · norm_num [slack11]
    · exact (n10 hi).elim
    · exact (n11 hi).elim
  have v10 (n0 : x + x - y ≠ 0) (n1 : x + y - z ≠ 0) (n3 : y + y - w ≠ 0) (n4 : y + w - (1-w) ≠ 0) (n7 : w + (1-y) - x ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) (n11 : (1-z) + (1-z) - z ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨10,?_⟩
    rw [cuts11_data_10.1]
    apply tight11 he h cuts11_data_10.2
    intro i hi
    fin_cases i
    · exact (n0 hi).elim
    · exact (n1 hi).elim
    · norm_num [slack11]
    · exact (n3 hi).elim
    · exact (n4 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n7 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n10 hi).elim
    · exact (n11 hi).elim
  have v11 (n0 : x + x - y ≠ 0) (n1 : x + y - z ≠ 0) (n2 : x + z - w ≠ 0) (n7 : w + (1-y) - x ≠ 0) (n8 : (1/2) + (1-y) - y ≠ 0) (n9 : (1-w) + (1-w) - x ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) (n11 : (1-z) + (1-z) - z ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨11,?_⟩
    rw [cuts11_data_11.1]
    apply tight11 he h cuts11_data_11.2
    intro i hi
    fin_cases i
    · exact (n0 hi).elim
    · exact (n1 hi).elim
    · exact (n2 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n7 hi).elim
    · exact (n8 hi).elim
    · exact (n9 hi).elim
    · exact (n10 hi).elim
    · exact (n11 hi).elim
  have v12 (n0 : x + x - y ≠ 0) (n1 : x + y - z ≠ 0) (n2 : x + z - w ≠ 0) (n3 : y + y - w ≠ 0) (n4 : y + w - (1-w) ≠ 0) (n9 : (1-w) + (1-w) - x ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) (n11 : (1-z) + (1-z) - z ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨12,?_⟩
    rw [cuts11_data_12.1]
    apply tight11 he h cuts11_data_12.2
    intro i hi
    fin_cases i
    · exact (n0 hi).elim
    · exact (n1 hi).elim
    · exact (n2 hi).elim
    · exact (n3 hi).elim
    · exact (n4 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n9 hi).elim
    · exact (n10 hi).elim
    · exact (n11 hi).elim
  have v13 (n0 : x + x - y ≠ 0) (n1 : x + y - z ≠ 0) (n2 : x + z - w ≠ 0) (n3 : y + y - w ≠ 0) (n8 : (1/2) + (1-y) - y ≠ 0) (n9 : (1-w) + (1-w) - x ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) (n11 : (1-z) + (1-z) - z ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨13,?_⟩
    rw [cuts11_data_13.1]
    apply tight11 he h cuts11_data_13.2
    intro i hi
    fin_cases i
    · exact (n0 hi).elim
    · exact (n1 hi).elim
    · exact (n2 hi).elim
    · exact (n3 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n8 hi).elim
    · exact (n9 hi).elim
    · exact (n10 hi).elim
    · exact (n11 hi).elim
  have v14 (n0 : x + x - y ≠ 0) (n1 : x + y - z ≠ 0) (n2 : x + z - w ≠ 0) (n5 : z + z - (1-w) ≠ 0) (n7 : w + (1-y) - x ≠ 0) (n8 : (1/2) + (1-y) - y ≠ 0) (n9 : (1-w) + (1-w) - x ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨14,?_⟩
    rw [cuts11_data_14.1]
    apply tight11 he h cuts11_data_14.2
    intro i hi
    fin_cases i
    · exact (n0 hi).elim
    · exact (n1 hi).elim
    · exact (n2 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n5 hi).elim
    · norm_num [slack11]
    · exact (n7 hi).elim
    · exact (n8 hi).elim
    · exact (n9 hi).elim
    · exact (n10 hi).elim
    · norm_num [slack11]
  have v15 (n0 : x + x - y ≠ 0) (n1 : x + y - z ≠ 0) (n2 : x + z - w ≠ 0) (n4 : y + w - (1-w) ≠ 0) (n5 : z + z - (1-w) ≠ 0) (n7 : w + (1-y) - x ≠ 0) (n8 : (1/2) + (1-y) - y ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨15,?_⟩
    rw [cuts11_data_15.1]
    apply tight11 he h cuts11_data_15.2
    intro i hi
    fin_cases i
    · exact (n0 hi).elim
    · exact (n1 hi).elim
    · exact (n2 hi).elim
    · norm_num [slack11]
    · exact (n4 hi).elim
    · exact (n5 hi).elim
    · norm_num [slack11]
    · exact (n7 hi).elim
    · exact (n8 hi).elim
    · norm_num [slack11]
    · exact (n10 hi).elim
    · norm_num [slack11]
  have v16 (n0 : x + x - y ≠ 0) (n1 : x + y - z ≠ 0) (n2 : x + z - w ≠ 0) (n3 : y + y - w ≠ 0) (n5 : z + z - (1-w) ≠ 0) (n8 : (1/2) + (1-y) - y ≠ 0) (n9 : (1-w) + (1-w) - x ≠ 0) (n10 : (1-w) + (1-z) - y ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨16,?_⟩
    rw [cuts11_data_16.1]
    apply tight11 he h cuts11_data_16.2
    intro i hi
    fin_cases i
    · exact (n0 hi).elim
    · exact (n1 hi).elim
    · exact (n2 hi).elim
    · exact (n3 hi).elim
    · norm_num [slack11]
    · exact (n5 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · exact (n8 hi).elim
    · exact (n9 hi).elim
    · exact (n10 hi).elim
    · norm_num [slack11]
  have v17 (n0 : x + x - y ≠ 0) (n1 : x + y - z ≠ 0) (n2 : x + z - w ≠ 0) (n3 : y + y - w ≠ 0) (n4 : y + w - (1-w) ≠ 0) (n5 : z + z - (1-w) ≠ 0) :
      row11 x y z w ∈ range cuts11 := by
    refine ⟨17,?_⟩
    rw [cuts11_data_17.1]
    apply tight11 he h cuts11_data_17.2
    intro i hi
    fin_cases i
    · exact (n0 hi).elim
    · exact (n1 hi).elim
    · exact (n2 hi).elim
    · exact (n3 hi).elim
    · exact (n4 hi).elim
    · exact (n5 hi).elim
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
    · norm_num [slack11]
  by_cases n7 : w + (1-y) - x = 0
  · by_cases n1 : x + y - z = 0
    · exfalso; linarith
    by_cases n2 : x + z - w = 0
    · exfalso; linarith
    by_cases n3 : y + y - w = 0
    · exfalso; linarith
    by_cases n5 : z + z - (1-w) = 0
    · by_cases n9 : (1-w) + (1-w) - x = 0
      · exfalso; linarith
      by_cases n10 : (1-w) + (1-z) - y = 0
      · exfalso; linarith
      by_cases n11 : (1-z) + (1-z) - z = 0
      · exfalso; linarith
      by_cases n6 : z + (1-x) - x = 0
      · by_cases n0 : x + x - y = 0
        · exfalso; linarith
        by_cases n4 : y + w - (1-w) = 0
        · by_cases n8 : (1/2) + (1-y) - y = 0
          · exfalso; linarith
          exact v13 n0 n1 n2 n3 n8 n9 n10 n11
        exact v12 n0 n1 n2 n3 n4 n9 n10 n11
      exact v4 n1 n2 n3 n6 n9 n10 n11
    by_cases n0 : x + x - y = 0
    · by_cases n6 : z + (1-x) - x = 0
      · exfalso; linarith
      by_cases n9 : (1-w) + (1-w) - x = 0
      · exfalso; linarith
      by_cases n10 : (1-w) + (1-z) - y = 0
      · exfalso; linarith
      exact v6 n1 n2 n3 n5 n6 n9 n10
    by_cases n4 : y + w - (1-w) = 0
    · by_cases n9 : (1-w) + (1-w) - x = 0
      · exfalso; linarith
      by_cases n10 : (1-w) + (1-z) - y = 0
      · exfalso; linarith
      by_cases n6 : z + (1-x) - x = 0
      · by_cases n8 : (1/2) + (1-y) - y = 0
        · exfalso; linarith
        exact v16 n0 n1 n2 n3 n5 n8 n9 n10
      exact v6 n1 n2 n3 n5 n6 n9 n10
    exact v17 n0 n1 n2 n3 n4 n5
  by_cases n4 : y + w - (1-w) = 0
  · by_cases n9 : (1-w) + (1-w) - x = 0
    · exfalso; linarith
    by_cases n10 : (1-w) + (1-z) - y = 0
    · exfalso; linarith
    by_cases n6 : z + (1-x) - x = 0
    · by_cases n0 : x + x - y = 0
      · exfalso; linarith
      by_cases n1 : x + y - z = 0
      · exfalso; linarith
      by_cases n2 : x + z - w = 0
      · exfalso; linarith
      by_cases n8 : (1/2) + (1-y) - y = 0
      · exfalso; linarith
      by_cases n5 : z + z - (1-w) = 0
      · by_cases n11 : (1-z) + (1-z) - z = 0
        · exfalso; linarith
        exact v11 n0 n1 n2 n7 n8 n9 n10 n11
      exact v14 n0 n1 n2 n5 n7 n8 n9 n10
    by_cases n8 : (1/2) + (1-y) - y = 0
    · by_cases n1 : x + y - z = 0
      · exfalso; linarith
      by_cases n2 : x + z - w = 0
      · exfalso; linarith
      by_cases n3 : y + y - w = 0
      · exfalso; linarith
      by_cases n5 : z + z - (1-w) = 0
      · by_cases n11 : (1-z) + (1-z) - z = 0
        · exfalso; linarith
        exact v4 n1 n2 n3 n6 n9 n10 n11
      exact v6 n1 n2 n3 n5 n6 n9 n10
    by_cases n11 : (1-z) + (1-z) - z = 0
    · by_cases n2 : x + z - w = 0
      · exfalso; linarith
      by_cases n5 : z + z - (1-w) = 0
      · exfalso; linarith
      by_cases n0 : x + x - y = 0
      · by_cases n3 : y + y - w = 0
        · exfalso; linarith
        exact v1 n2 n3 n5 n6 n7 n8 n9 n10
      exact v8 n0 n2 n5 n6 n7 n8 n9 n10
    exact v0 n6 n7 n8 n9 n10 n11
  by_cases n5 : z + z - (1-w) = 0
  · by_cases n10 : (1-w) + (1-z) - y = 0
    · exfalso; linarith
    by_cases n11 : (1-z) + (1-z) - z = 0
    · exfalso; linarith
    by_cases n1 : x + y - z = 0
    · by_cases n6 : z + (1-x) - x = 0
      · exfalso; linarith
      by_cases n8 : (1/2) + (1-y) - y = 0
      · exfalso; linarith
      by_cases n9 : (1-w) + (1-w) - x = 0
      · exfalso; linarith
      exact v0 n6 n7 n8 n9 n10 n11
    by_cases n0 : x + x - y = 0
    · by_cases n6 : z + (1-x) - x = 0
      · exfalso; linarith
      by_cases n9 : (1-w) + (1-w) - x = 0
      · exfalso; linarith
      by_cases n3 : y + y - w = 0
      · by_cases n8 : (1/2) + (1-y) - y = 0
        · exfalso; linarith
        exact v0 n6 n7 n8 n9 n10 n11
      exact v3 n1 n3 n4 n6 n7 n9 n10 n11
    by_cases n3 : y + y - w = 0
    · by_cases n8 : (1/2) + (1-y) - y = 0
      · exfalso; linarith
      exact v9 n0 n1 n4 n7 n8 n10 n11
    exact v10 n0 n1 n3 n4 n7 n10 n11
  by_cases n6 : z + (1-x) - x = 0
  · by_cases n0 : x + x - y = 0
    · exfalso; linarith
    by_cases n1 : x + y - z = 0
    · exfalso; linarith
    by_cases n2 : x + z - w = 0
    · by_cases n10 : (1-w) + (1-z) - y = 0
      · exfalso; linarith
      by_cases n11 : (1-z) + (1-z) - z = 0
      · exfalso; linarith
      by_cases n3 : y + y - w = 0
      · by_cases n8 : (1/2) + (1-y) - y = 0
        · exfalso; linarith
        exact v9 n0 n1 n4 n7 n8 n10 n11
      exact v10 n0 n1 n3 n4 n7 n10 n11
    by_cases n3 : y + y - w = 0
    · by_cases n8 : (1/2) + (1-y) - y = 0
      · exfalso; linarith
      by_cases n10 : (1-w) + (1-z) - y = 0
      · exfalso; linarith
      exact v15 n0 n1 n2 n4 n5 n7 n8 n10
    exact v17 n0 n1 n2 n3 n4 n5
  by_cases n8 : (1/2) + (1-y) - y = 0
  · by_cases n1 : x + y - z = 0
    · exfalso; linarith
    by_cases n3 : y + y - w = 0
    · exfalso; linarith
    by_cases n11 : (1-z) + (1-z) - z = 0
    · by_cases n2 : x + z - w = 0
      · exfalso; linarith
      by_cases n0 : x + x - y = 0
      · by_cases n9 : (1-w) + (1-w) - x = 0
        · exfalso; linarith
        exact v7 n1 n2 n3 n4 n5 n6 n7 n9
      exact v17 n0 n1 n2 n3 n4 n5
    exact v5 n1 n3 n4 n5 n6 n7 n11
  exact v2 n4 n5 n6 n7 n8

end JointCuts
