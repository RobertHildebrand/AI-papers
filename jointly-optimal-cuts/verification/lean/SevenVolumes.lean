import Seven
import VolumeTree

namespace JointCuts

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def sevenRat : Fin 4 → Fin 6 → ℚ :=
  ![![1/6,1/3,1/2,2/3,5/6,1],
    ![2/5,4/5,1/2,1/5,3/5,1],
    ![3/4,1/3,1/2,2/3,1/4,1],
    ![3/4,5/8,1/2,3/8,1/4,1]]

theorem sevenRat_real : realRows sevenRat = sevenVertices := by
  funext i j
  fin_cases i <;> fin_cases j
  · change ((1/6 : ℚ) : ℝ) = 1/6; norm_num
  · change ((1/3 : ℚ) : ℝ) = 1/3; norm_num
  · change ((1/2 : ℚ) : ℝ) = 1/2; norm_num
  · change ((2/3 : ℚ) : ℝ) = 1-(1/3); norm_num
  · change ((5/6 : ℚ) : ℝ) = 1-(1/6); norm_num
  · change ((1 : ℚ) : ℝ) = 1; norm_num
  · change ((2/5 : ℚ) : ℝ) = 2/5; norm_num
  · change ((4/5 : ℚ) : ℝ) = 4/5; norm_num
  · change ((1/2 : ℚ) : ℝ) = 1/2; norm_num
  · change ((1/5 : ℚ) : ℝ) = 1-(4/5); norm_num
  · change ((3/5 : ℚ) : ℝ) = 1-(2/5); norm_num
  · change ((1 : ℚ) : ℝ) = 1; norm_num
  · change ((3/4 : ℚ) : ℝ) = 3/4; norm_num
  · change ((1/3 : ℚ) : ℝ) = 1/3; norm_num
  · change ((1/2 : ℚ) : ℝ) = 1/2; norm_num
  · change ((2/3 : ℚ) : ℝ) = 1-(1/3); norm_num
  · change ((1/4 : ℚ) : ℝ) = 1-(3/4); norm_num
  · change ((1 : ℚ) : ℝ) = 1; norm_num
  · change ((3/4 : ℚ) : ℝ) = 3/4; norm_num
  · change ((5/8 : ℚ) : ℝ) = 5/8; norm_num
  · change ((1/2 : ℚ) : ℝ) = 1/2; norm_num
  · change ((3/8 : ℚ) : ℝ) = 1-(5/8); norm_num
  · change ((1/4 : ℚ) : ℝ) = 1-(3/4); norm_num
  · change ((1 : ℚ) : ℝ) = 1; norm_num

theorem sevenRat_pos : ∀ i j, 0 < sevenRat i j := by decide +kernel

theorem seven_check {k : ℕ} (I : Fin k → Fin 4) (T : VolumeTree k 6) (q : ℚ)
    (he : T.eval (sevenRat ∘ I) = some q) :
    unionScore (sevenVertices ∘ I) = (q : ℝ) := by
  rw [← sevenRat_real]
  exact T.sound (sevenRat ∘ I) (fun i j => sevenRat_pos _ j) q he

/-- 6 terminal simplices. -/
theorem score7_01 :
    unionScore (sevenVertices ∘ (![0,1] : Fin 2 → Fin 4)) = 277/2160 := by
  have hv := seven_check (![0,1] : Fin 2 → Fin 4)
    (.branch 1 3 (1) (.branch 1 4 (1/2) (.leaf 0) (.branch 0 4 (1) (.leaf 0) (.leaf 1))) (.branch 0 3 (2) (.branch 0 4 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (277/2160) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

/-- 2 terminal simplices. -/
theorem score7_02 :
    unionScore (sevenVertices ∘ (![0,2] : Fin 2 → Fin 4)) = 1/8 := by
  have hv := seven_check (![0,2] : Fin 2 → Fin 4)
    (.branch 0 4 (1) (.leaf 0) (.leaf 1)) (1/8) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

/-- 6 terminal simplices. -/
theorem score7_03 :
    unionScore (sevenVertices ∘ (![0,3] : Fin 2 → Fin 4)) = 103/810 := by
  have hv := seven_check (![0,3] : Fin 2 → Fin 4)
    (.branch 0 4 (1) (.branch 0 3 (1/2) (.leaf 0) (.branch 1 3 (1) (.leaf 0) (.leaf 1))) (.branch 1 4 (2) (.branch 1 3 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (103/810) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

/-- 6 terminal simplices. -/
theorem score7_12 :
    unionScore (sevenVertices ∘ (![1,2] : Fin 2 → Fin 4)) = 961/8640 := by
  have hv := seven_check (![1,2] : Fin 2 → Fin 4)
    (.branch 3 1 (1) (.branch 3 4 (3/4) (.leaf 0) (.branch 0 4 (1) (.leaf 0) (.leaf 1))) (.branch 0 1 (4/3) (.branch 0 4 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (961/8640) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

/-- 6 terminal simplices. -/
theorem score7_13 :
    unionScore (sevenVertices ∘ (![1,3] : Fin 2 → Fin 4)) = 22/225 := by
  have hv := seven_check (![1,3] : Fin 2 → Fin 4)
    (.branch 0 4 (1) (.branch 0 1 (1/2) (.leaf 0) (.branch 3 1 (1) (.leaf 0) (.leaf 1))) (.branch 3 4 (2) (.branch 3 1 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (22/225) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

/-- 2 terminal simplices. -/
theorem score7_23 :
    unionScore (sevenVertices ∘ (![2,3] : Fin 2 → Fin 4)) = 34/405 := by
  have hv := seven_check (![2,3] : Fin 2 → Fin 4)
    (.branch 1 3 (1) (.leaf 0) (.leaf 1)) (34/405) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

/-- 13 terminal simplices. -/
theorem score7_012 :
    unionScore (sevenVertices ∘ (![0,1,2] : Fin 3 → Fin 4)) = 17/108 := by
  have hv := seven_check (![0,1,2] : Fin 3 → Fin 4)
    (.branch 1 3 (1) (.branch 1 4 (1/2) (.branch 0 4 (1) (.leaf 0) (.leaf 2)) (.branch 0 4 (1) (.branch 0 1 (2) (.leaf 0) (.leaf 2)) (.leaf 2))) (.branch 0 3 (2) (.branch 0 4 (1) (.leaf 0) (.branch 3 4 (1/2) (.leaf 1) (.branch 3 4 (3/4) (.leaf 1) (.leaf 2)))) (.branch 0 4 (1) (.leaf 1) (.branch 3 4 (3/4) (.leaf 1) (.branch 0 4 (3/2) (.leaf 1) (.leaf 2)))))) (17/108) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

/-- 14 terminal simplices. -/
theorem score7_013 :
    unionScore (sevenVertices ∘ (![0,1,3] : Fin 3 → Fin 4)) = 163/1080 := by
  have hv := seven_check (![0,1,3] : Fin 3 → Fin 4)
    (.branch 1 3 (1) (.branch 1 4 (1/2) (.branch 0 4 (3/4) (.leaf 0) (.branch 1 4 (3/2) (.leaf 0) (.leaf 2))) (.branch 0 4 (1) (.branch 0 1 (3/2) (.leaf 0) (.leaf 2)) (.leaf 2))) (.branch 0 3 (2) (.branch 0 4 (1) (.leaf 0) (.branch 3 4 (2/3) (.leaf 1) (.branch 3 4 (1) (.leaf 1) (.leaf 2)))) (.branch 0 4 (4/3) (.leaf 1) (.branch 0 4 (2) (.leaf 1) (.branch 3 4 (2) (.leaf 1) (.leaf 2)))))) (163/1080) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

/-- 8 terminal simplices. -/
theorem score7_023 :
    unionScore (sevenVertices ∘ (![0,2,3] : Fin 3 → Fin 4)) = 227/1620 := by
  have hv := seven_check (![0,2,3] : Fin 3 → Fin 4)
    (.branch 0 4 (1) (.branch 0 3 (1/2) (.leaf 0) (.branch 1 3 (1) (.leaf 0) (.leaf 2))) (.branch 1 4 (2) (.branch 1 3 (1) (.leaf 1) (.branch 4 3 (1/2) (.leaf 1) (.leaf 2))) (.branch 1 3 (1) (.leaf 1) (.leaf 2)))) (227/1620) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

/-- 9 terminal simplices. -/
theorem score7_123 :
    unionScore (sevenVertices ∘ (![1,2,3] : Fin 3 → Fin 4)) = 113/960 := by
  have hv := seven_check (![1,2,3] : Fin 3 → Fin 4)
    (.branch 3 1 (1) (.branch 3 4 (3/4) (.branch 0 4 (5/8) (.leaf 0) (.branch 3 4 (5/4) (.leaf 0) (.leaf 2))) (.branch 0 4 (1) (.branch 0 3 (5/6) (.leaf 0) (.leaf 2)) (.leaf 2))) (.branch 0 1 (4/3) (.branch 0 4 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (113/960) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

/-- 18 terminal simplices. -/
theorem score7_0123 :
    unionScore (sevenVertices ∘ (![0,1,2,3] : Fin 4 → Fin 4)) = 59/360 := by
  have hv := seven_check (![0,1,2,3] : Fin 4 → Fin 4)
    (.branch 1 3 (1) (.branch 1 4 (1/2) (.branch 0 4 (1) (.leaf 0) (.leaf 2)) (.branch 0 4 (1) (.branch 0 1 (2) (.leaf 0) (.leaf 2)) (.leaf 2))) (.branch 0 3 (2) (.branch 0 4 (1) (.leaf 0) (.branch 3 4 (1/2) (.leaf 1) (.branch 3 4 (3/4) (.branch 3 4 (5/4) (.leaf 1) (.leaf 3)) (.leaf 3)))) (.branch 0 4 (1) (.leaf 1) (.branch 3 4 (3/4) (.branch 3 4 (5/4) (.leaf 1) (.branch 0 4 (5/2) (.leaf 1) (.leaf 3))) (.branch 0 4 (3/2) (.branch 0 3 (10/3) (.branch 0 4 (5/2) (.leaf 1) (.leaf 3)) (.leaf 3)) (.leaf 3)))))) (59/360) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

end JointCuts
