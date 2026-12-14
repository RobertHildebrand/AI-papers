import VolumeTree
import Classification
import Multipliers
open Set MeasureTheory Function
namespace JointCuts
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

def rows11 : Fin 18 → Fin 10 → ℚ :=
  ![![1/10,1/5,3/10,2/5,1/2,3/5,7/10,4/5,9/10,1],
    ![2/9,4/9,2/3,5/18,1/2,13/18,1/3,5/9,7/9,1],
    ![2/9,4/9,2/3,8/9,1/2,1/9,1/3,5/9,7/9,1],
    ![3/8,3/4,5/24,7/12,1/2,5/12,19/24,1/4,5/8,1],
    ![3/8,3/4,7/16,1/8,1/2,7/8,9/16,1/4,5/8,1],
    ![3/8,3/4,7/16,13/16,1/2,3/16,9/16,1/4,5/8,1],
    ![3/8,3/4,2/3,1/8,1/2,7/8,1/3,1/4,5/8,1],
    ![3/8,3/4,2/3,7/12,1/2,5/12,1/3,1/4,5/8,1],
    ![7/15,1/5,2/3,2/5,1/2,3/5,1/3,4/5,8/15,1],
    ![4/7,5/14,1/7,5/7,1/2,2/7,6/7,9/14,3/7,1],
    ![4/7,3/4,1/7,5/7,1/2,2/7,6/7,1/4,3/7,1],
    ![13/20,1/5,3/10,2/5,1/2,3/5,7/10,4/5,7/20,1],
    ![13/20,3/4,3/10,2/5,1/2,3/5,7/10,1/4,7/20,1],
    ![9/13,7/13,5/13,3/13,1/2,10/13,8/13,6/13,4/13,1],
    ![5/6,1/5,2/3,2/5,1/2,3/5,1/3,4/5,1/6,1],
    ![5/6,7/24,2/3,7/12,1/2,5/12,1/3,17/24,1/6,1],
    ![5/6,4/9,2/3,5/18,1/2,13/18,1/3,5/9,1/6,1],
    ![5/6,3/4,2/3,7/12,1/2,5/12,1/3,1/4,1/6,1]]

noncomputable def cuts11 := realRows rows11

theorem rows11_pos : ∀ i j, 0 < rows11 i j := by decide +kernel

def single11 (i : Fin 18) : ℚ := 1 / (Nat.factorial 10 * (List.ofFn (rows11 i)).prod)

theorem single11_score (i : Fin 18) :
    unionScore (cuts11 ∘ (![i] : Fin 1 → Fin 18)) = (single11 i : ℝ) := by
  have he : (VolumeTree.leaf 0 : VolumeTree 1 10).eval (rows11 ∘ ![i]) = some (single11 i) := by
    rw [VolumeTree.eval, if_pos]
    · rfl
    · intro t j
      fin_cases t
      exact le_rfl
  exact VolumeTree.sound _ _ (fun t j => rows11_pos _ j) _ he

noncomputable def pair11 (i j : Fin 18) := cuts11 ∘ (![i,j] : Fin 2 → Fin 18)

/-- 70 terminal simplices. -/
theorem pair11_score_2 : unionScore (pair11 0 2) = 599789/508032000 := by
  have he : ((.branch 3 5 (1) (.branch 3 6 (3/4) (.branch 3 7 (1/2) (.branch 3 8 (1/4) (.leaf 0) (.branch 2 8 (1/3) (.leaf 0) (.branch 1 8 (1/2) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.leaf 1))))) (.branch 2 7 (2/3) (.branch 2 8 (1/3) (.leaf 0) (.branch 1 8 (1/2) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.leaf 1)))) (.branch 1 7 (1) (.branch 1 8 (1/2) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.leaf 1))) (.branch 0 7 (2) (.branch 0 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1))))) (.branch 2 6 (1) (.branch 2 7 (2/3) (.branch 2 8 (1/3) (.leaf 0) (.branch 1 8 (1/2) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.leaf 1)))) (.branch 1 7 (1) (.branch 1 8 (1/2) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.leaf 1))) (.branch 0 7 (2) (.branch 0 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1)))) (.branch 1 6 (3/2) (.branch 1 7 (1) (.branch 1 8 (1/2) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.leaf 1))) (.branch 0 7 (2) (.branch 0 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (.branch 0 6 (3) (.branch 0 7 (2) (.branch 0 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.branch 2 5 (4/3) (.branch 2 6 (1) (.branch 2 7 (2/3) (.branch 2 8 (1/3) (.leaf 0) (.branch 1 8 (1/2) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.leaf 1)))) (.branch 1 7 (1) (.branch 1 8 (1/2) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.leaf 1))) (.branch 0 7 (2) (.branch 0 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1)))) (.branch 1 6 (3/2) (.branch 1 7 (1) (.branch 1 8 (1/2) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.leaf 1))) (.branch 0 7 (2) (.branch 0 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (.branch 0 6 (3) (.branch 0 7 (2) (.branch 0 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))) (.branch 1 5 (2) (.branch 1 6 (3/2) (.branch 1 7 (1) (.branch 1 8 (1/2) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.leaf 1))) (.branch 0 7 (2) (.branch 0 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (.branch 0 6 (3) (.branch 0 7 (2) (.branch 0 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.branch 0 5 (4) (.branch 0 6 (3) (.branch 0 7 (2) (.branch 0 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1))))) : VolumeTree 2 10).eval (rows11 ∘ ![0,2]) = some (599789/508032000) := by decide +kernel
  have h := VolumeTree.sound _ _ (fun t j => rows11_pos _ j) _ he
  change unionScore (pair11 0 2) = ((599789/508032000 : ℚ) : ℝ) at h
  norm_num at h
  exact h

/-- 70 terminal simplices. -/
theorem pair11_score_4 : unionScore (pair11 0 4) = 399647/367416000 := by
  have he : ((.branch 1 7 (1) (.branch 1 3 (1/2) (.branch 1 8 (1/2) (.branch 1 6 (1/4) (.leaf 0) (.branch 0 6 (1/2) (.leaf 0) (.branch 5 6 (1/2) (.leaf 0) (.branch 2 6 (1) (.leaf 0) (.leaf 1))))) (.branch 0 8 (1) (.branch 0 6 (1/2) (.leaf 0) (.branch 5 6 (1/2) (.leaf 0) (.branch 2 6 (1) (.leaf 0) (.leaf 1)))) (.branch 5 8 (1) (.branch 5 6 (1/2) (.leaf 0) (.branch 2 6 (1) (.leaf 0) (.leaf 1))) (.branch 2 8 (2) (.branch 2 6 (1) (.leaf 0) (.leaf 1)) (.leaf 1))))) (.branch 0 3 (1) (.branch 0 8 (1) (.branch 0 6 (1/2) (.leaf 0) (.branch 5 6 (1/2) (.leaf 0) (.branch 2 6 (1) (.leaf 0) (.leaf 1)))) (.branch 5 8 (1) (.branch 5 6 (1/2) (.leaf 0) (.branch 2 6 (1) (.leaf 0) (.leaf 1))) (.branch 2 8 (2) (.branch 2 6 (1) (.leaf 0) (.leaf 1)) (.leaf 1)))) (.branch 5 3 (1) (.branch 5 8 (1) (.branch 5 6 (1/2) (.leaf 0) (.branch 2 6 (1) (.leaf 0) (.leaf 1))) (.branch 2 8 (2) (.branch 2 6 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (.branch 2 3 (2) (.branch 2 8 (2) (.branch 2 6 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.branch 0 7 (2) (.branch 0 3 (1) (.branch 0 8 (1) (.branch 0 6 (1/2) (.leaf 0) (.branch 5 6 (1/2) (.leaf 0) (.branch 2 6 (1) (.leaf 0) (.leaf 1)))) (.branch 5 8 (1) (.branch 5 6 (1/2) (.leaf 0) (.branch 2 6 (1) (.leaf 0) (.leaf 1))) (.branch 2 8 (2) (.branch 2 6 (1) (.leaf 0) (.leaf 1)) (.leaf 1)))) (.branch 5 3 (1) (.branch 5 8 (1) (.branch 5 6 (1/2) (.leaf 0) (.branch 2 6 (1) (.leaf 0) (.leaf 1))) (.branch 2 8 (2) (.branch 2 6 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (.branch 2 3 (2) (.branch 2 8 (2) (.branch 2 6 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))) (.branch 5 7 (2) (.branch 5 3 (1) (.branch 5 8 (1) (.branch 5 6 (1/2) (.leaf 0) (.branch 2 6 (1) (.leaf 0) (.leaf 1))) (.branch 2 8 (2) (.branch 2 6 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (.branch 2 3 (2) (.branch 2 8 (2) (.branch 2 6 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.branch 2 7 (4) (.branch 2 3 (2) (.branch 2 8 (2) (.branch 2 6 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1))))) : VolumeTree 2 10).eval (rows11 ∘ ![0,4]) = some (399647/367416000) := by decide +kernel
  have h := VolumeTree.sound _ _ (fun t j => rows11_pos _ j) _ he
  change unionScore (pair11 0 4) = ((399647/367416000 : ℚ) : ℝ) at h
  norm_num at h
  exact h

/-- 70 terminal simplices. -/
theorem pair11_score_6 : unionScore (pair11 0 6) = 529619/459270000 := by
  have he : ((.branch 1 7 (1) (.branch 1 6 (2/3) (.branch 1 3 (1/2) (.branch 1 8 (1/2) (.leaf 0) (.branch 2 8 (3/4) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.branch 5 8 (1) (.leaf 0) (.leaf 1))))) (.branch 2 3 (3/4) (.branch 2 8 (3/4) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.branch 5 8 (1) (.leaf 0) (.leaf 1)))) (.branch 0 3 (1) (.branch 0 8 (1) (.leaf 0) (.branch 5 8 (1) (.leaf 0) (.leaf 1))) (.branch 5 3 (1) (.branch 5 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1))))) (.branch 2 6 (1) (.branch 2 3 (3/4) (.branch 2 8 (3/4) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.branch 5 8 (1) (.leaf 0) (.leaf 1)))) (.branch 0 3 (1) (.branch 0 8 (1) (.leaf 0) (.branch 5 8 (1) (.leaf 0) (.leaf 1))) (.branch 5 3 (1) (.branch 5 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1)))) (.branch 0 6 (4/3) (.branch 0 3 (1) (.branch 0 8 (1) (.leaf 0) (.branch 5 8 (1) (.leaf 0) (.leaf 1))) (.branch 5 3 (1) (.branch 5 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (.branch 5 6 (4/3) (.branch 5 3 (1) (.branch 5 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.branch 2 7 (3/2) (.branch 2 6 (1) (.branch 2 3 (3/4) (.branch 2 8 (3/4) (.leaf 0) (.branch 0 8 (1) (.leaf 0) (.branch 5 8 (1) (.leaf 0) (.leaf 1)))) (.branch 0 3 (1) (.branch 0 8 (1) (.leaf 0) (.branch 5 8 (1) (.leaf 0) (.leaf 1))) (.branch 5 3 (1) (.branch 5 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1)))) (.branch 0 6 (4/3) (.branch 0 3 (1) (.branch 0 8 (1) (.leaf 0) (.branch 5 8 (1) (.leaf 0) (.leaf 1))) (.branch 5 3 (1) (.branch 5 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (.branch 5 6 (4/3) (.branch 5 3 (1) (.branch 5 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))) (.branch 0 7 (2) (.branch 0 6 (4/3) (.branch 0 3 (1) (.branch 0 8 (1) (.leaf 0) (.branch 5 8 (1) (.leaf 0) (.leaf 1))) (.branch 5 3 (1) (.branch 5 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (.branch 5 6 (4/3) (.branch 5 3 (1) (.branch 5 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.branch 5 7 (2) (.branch 5 6 (4/3) (.branch 5 3 (1) (.branch 5 8 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1))))) : VolumeTree 2 10).eval (rows11 ∘ ![0,6]) = some (529619/459270000) := by decide +kernel
  have h := VolumeTree.sound _ _ (fun t j => rows11_pos _ j) _ he
  change unionScore (pair11 0 6) = ((529619/459270000 : ℚ) : ℝ) at h
  norm_num at h
  exact h

/-- 70 terminal simplices. -/
theorem pair11_score_10 : unionScore (pair11 0 10) = 26153789/23218650000 := by
  have he : ((.branch 1 7 (1) (.branch 1 8 (6/7) (.branch 1 5 (4/7) (.branch 1 2 (2/7) (.leaf 0) (.branch 0 2 (1/3) (.leaf 0) (.branch 3 2 (1/2) (.leaf 0) (.branch 6 2 (1) (.leaf 0) (.leaf 1))))) (.branch 0 5 (2/3) (.branch 0 2 (1/3) (.leaf 0) (.branch 3 2 (1/2) (.leaf 0) (.branch 6 2 (1) (.leaf 0) (.leaf 1)))) (.branch 3 5 (1) (.branch 3 2 (1/2) (.leaf 0) (.branch 6 2 (1) (.leaf 0) (.leaf 1))) (.branch 6 5 (2) (.branch 6 2 (1) (.leaf 0) (.leaf 1)) (.leaf 1))))) (.branch 0 8 (1) (.branch 0 5 (2/3) (.branch 0 2 (1/3) (.leaf 0) (.branch 3 2 (1/2) (.leaf 0) (.branch 6 2 (1) (.leaf 0) (.leaf 1)))) (.branch 3 5 (1) (.branch 3 2 (1/2) (.leaf 0) (.branch 6 2 (1) (.leaf 0) (.leaf 1))) (.branch 6 5 (2) (.branch 6 2 (1) (.leaf 0) (.leaf 1)) (.leaf 1)))) (.branch 3 8 (3/2) (.branch 3 5 (1) (.branch 3 2 (1/2) (.leaf 0) (.branch 6 2 (1) (.leaf 0) (.leaf 1))) (.branch 6 5 (2) (.branch 6 2 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (.branch 6 8 (3) (.branch 6 5 (2) (.branch 6 2 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.branch 0 7 (7/6) (.branch 0 8 (1) (.branch 0 5 (2/3) (.branch 0 2 (1/3) (.leaf 0) (.branch 3 2 (1/2) (.leaf 0) (.branch 6 2 (1) (.leaf 0) (.leaf 1)))) (.branch 3 5 (1) (.branch 3 2 (1/2) (.leaf 0) (.branch 6 2 (1) (.leaf 0) (.leaf 1))) (.branch 6 5 (2) (.branch 6 2 (1) (.leaf 0) (.leaf 1)) (.leaf 1)))) (.branch 3 8 (3/2) (.branch 3 5 (1) (.branch 3 2 (1/2) (.leaf 0) (.branch 6 2 (1) (.leaf 0) (.leaf 1))) (.branch 6 5 (2) (.branch 6 2 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (.branch 6 8 (3) (.branch 6 5 (2) (.branch 6 2 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))) (.branch 3 7 (7/4) (.branch 3 8 (3/2) (.branch 3 5 (1) (.branch 3 2 (1/2) (.leaf 0) (.branch 6 2 (1) (.leaf 0) (.leaf 1))) (.branch 6 5 (2) (.branch 6 2 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) (.branch 6 8 (3) (.branch 6 5 (2) (.branch 6 2 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.branch 6 7 (7/2) (.branch 6 8 (3) (.branch 6 5 (2) (.branch 6 2 (1) (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1))))) : VolumeTree 2 10).eval (rows11 ∘ ![0,10]) = some (26153789/23218650000) := by decide +kernel
  have h := VolumeTree.sound _ _ (fun t j => rows11_pos _ j) _ he
  change unionScore (pair11 0 10) = ((26153789/23218650000 : ℚ) : ℝ) at h
  norm_num at h
  exact h

/-- 6 terminal simplices. -/
theorem pair11_score_14 : unionScore (pair11 0 14) = 4325/3919104 := by
  have he : ((.branch 0 8 (1) (.branch 0 6 (1/2) (.leaf 0) (.branch 2 6 (1) (.leaf 0) (.leaf 1))) (.branch 2 8 (2) (.branch 2 6 (1) (.leaf 0) (.leaf 1)) (.leaf 1))) : VolumeTree 2 10).eval (rows11 ∘ ![0,14]) = some (4325/3919104) := by decide +kernel
  have h := VolumeTree.sound _ _ (fun t j => rows11_pos _ j) _ he
  change unionScore (pair11 0 14) = ((4325/3919104 : ℚ) : ℝ) at h
  norm_num at h
  exact h

end JointCuts
