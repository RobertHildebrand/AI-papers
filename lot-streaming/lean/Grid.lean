import Search
namespace Grid
open Lot
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
def Optimal (P : Data) (m U N B : Nat) := Feasible P m U N B ∧
  ∀ i, i < B → ¬ Feasible P m U N i
theorem cert (P : Data) (m U N B : Nat)
    (yes : test P m U N B = true) (no : test P m U N (B-1) = false) :
    Optimal P m U N B := by
  refine ⟨(correct P m U N B).mp yes,?_⟩
  intro i hi f
  have e := (correct P m U N (B-1)).mpr (monotone P f (by omega))
  rw [no] at e
  contradiction

theorem grid0_50 : Optimal ⟨1,1,5,by decide,by decide⟩ 1 100 50 5 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid0_50
theorem grid0_100 : Optimal ⟨1,1,5,by decide,by decide⟩ 1 100 100 5 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid0_100
theorem grid1_50 : Optimal ⟨3,1,5,by decide,by decide⟩ 1 100 50 9 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid1_50
theorem grid1_100 : Optimal ⟨3,1,5,by decide,by decide⟩ 1 100 100 9 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid1_100
theorem grid2_50 : Optimal ⟨5,1,5,by decide,by decide⟩ 1 100 50 14 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid2_50
theorem grid2_100 : Optimal ⟨5,1,5,by decide,by decide⟩ 1 100 100 14 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid2_100
theorem grid3_50 : Optimal ⟨15,1,5,by decide,by decide⟩ 1 100 50 262 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid3_50
theorem grid3_100 : Optimal ⟨15,1,5,by decide,by decide⟩ 1 100 100 262 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid3_100
theorem grid4_50 : Optimal ⟨25,1,5,by decide,by decide⟩ 1 100 50 762 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid4_50
theorem grid4_100 : Optimal ⟨25,1,5,by decide,by decide⟩ 1 100 100 762 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid4_100
theorem grid5_50 : Optimal ⟨1,1,5,by decide,by decide⟩ 4 100 50 5 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid5_50
theorem grid5_100 : Optimal ⟨1,1,5,by decide,by decide⟩ 4 100 100 5 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid5_100
theorem grid6_50 : Optimal ⟨3,1,5,by decide,by decide⟩ 4 100 50 9 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid6_50
theorem grid6_100 : Optimal ⟨3,1,5,by decide,by decide⟩ 4 100 100 9 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid6_100
theorem grid7_50 : Optimal ⟨5,1,5,by decide,by decide⟩ 4 100 50 12 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid7_50
theorem grid7_100 : Optimal ⟨5,1,5,by decide,by decide⟩ 4 100 100 12 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid7_100
theorem grid8_50 : Optimal ⟨15,1,5,by decide,by decide⟩ 4 100 50 32 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid8_50
theorem grid8_100 : Optimal ⟨15,1,5,by decide,by decide⟩ 4 100 100 32 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid8_100
theorem grid9_50 : Optimal ⟨25,1,5,by decide,by decide⟩ 4 100 50 70 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid9_50
theorem grid9_100 : Optimal ⟨25,1,5,by decide,by decide⟩ 4 100 100 70 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid9_100
theorem grid10_50 : Optimal ⟨1,1,5,by decide,by decide⟩ 9 100 50 5 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid10_50
theorem grid10_100 : Optimal ⟨1,1,5,by decide,by decide⟩ 9 100 100 5 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid10_100
theorem grid11_50 : Optimal ⟨3,1,5,by decide,by decide⟩ 9 100 50 9 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid11_50
theorem grid11_100 : Optimal ⟨3,1,5,by decide,by decide⟩ 9 100 100 9 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid11_100
theorem grid12_50 : Optimal ⟨5,1,5,by decide,by decide⟩ 9 100 50 12 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid12_50
theorem grid12_100 : Optimal ⟨5,1,5,by decide,by decide⟩ 9 100 100 12 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid12_100
theorem grid13_50 : Optimal ⟨15,1,5,by decide,by decide⟩ 9 100 50 29 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid13_50
theorem grid13_100 : Optimal ⟨15,1,5,by decide,by decide⟩ 9 100 100 29 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid13_100
theorem grid14_50 : Optimal ⟨25,1,5,by decide,by decide⟩ 9 100 50 45 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid14_50
theorem grid14_100 : Optimal ⟨25,1,5,by decide,by decide⟩ 9 100 100 45 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid14_100
theorem grid15_50 : Optimal ⟨1,5,5,by decide,by decide⟩ 1 100 50 17 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid15_50
theorem grid15_100 : Optimal ⟨1,5,5,by decide,by decide⟩ 1 100 100 17 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid15_100
theorem grid16_50 : Optimal ⟨3,5,5,by decide,by decide⟩ 1 100 50 28 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid16_50
theorem grid16_100 : Optimal ⟨3,5,5,by decide,by decide⟩ 1 100 100 28 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid16_100
theorem grid17_50 : Optimal ⟨1,1,1,by decide,by decide⟩ 1 100 50 8 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid17_50
theorem grid17_100 : Optimal ⟨1,1,1,by decide,by decide⟩ 1 100 100 8 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid17_100
theorem grid18_50 : Optimal ⟨3,1,1,by decide,by decide⟩ 1 100 50 56 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid18_50
theorem grid18_100 : Optimal ⟨3,1,1,by decide,by decide⟩ 1 100 100 55 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid18_100
theorem grid19_50 : Optimal ⟨5,1,1,by decide,by decide⟩ 1 100 50 154 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid19_50
theorem grid19_100 : Optimal ⟨5,1,1,by decide,by decide⟩ 1 100 100 154 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid19_100
theorem grid20_50 : Optimal ⟨1,5,5,by decide,by decide⟩ 4 100 50 17 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid20_50
theorem grid20_100 : Optimal ⟨1,5,5,by decide,by decide⟩ 4 100 100 17 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid20_100
theorem grid21_50 : Optimal ⟨3,5,5,by decide,by decide⟩ 4 100 50 28 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid21_50
theorem grid21_100 : Optimal ⟨3,5,5,by decide,by decide⟩ 4 100 100 28 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid21_100
theorem grid22_50 : Optimal ⟨1,1,1,by decide,by decide⟩ 4 100 50 7 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid22_50
theorem grid22_100 : Optimal ⟨1,1,1,by decide,by decide⟩ 4 100 100 7 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid22_100
theorem grid23_50 : Optimal ⟨3,1,1,by decide,by decide⟩ 4 100 50 16 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid23_50
theorem grid23_100 : Optimal ⟨3,1,1,by decide,by decide⟩ 4 100 100 16 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid23_100
theorem grid24_50 : Optimal ⟨5,1,1,by decide,by decide⟩ 4 100 50 28 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid24_50
theorem grid24_100 : Optimal ⟨5,1,1,by decide,by decide⟩ 4 100 100 28 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid24_100
theorem grid25_50 : Optimal ⟨1,5,5,by decide,by decide⟩ 9 100 50 17 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid25_50
theorem grid25_100 : Optimal ⟨1,5,5,by decide,by decide⟩ 9 100 100 17 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid25_100
theorem grid26_50 : Optimal ⟨3,5,5,by decide,by decide⟩ 9 100 50 28 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid26_50
theorem grid26_100 : Optimal ⟨3,5,5,by decide,by decide⟩ 9 100 100 28 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid26_100
theorem grid27_50 : Optimal ⟨1,1,1,by decide,by decide⟩ 9 100 50 7 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid27_50
theorem grid27_100 : Optimal ⟨1,1,1,by decide,by decide⟩ 9 100 100 7 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid27_100
theorem grid28_50 : Optimal ⟨3,1,1,by decide,by decide⟩ 9 100 50 15 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid28_50
theorem grid28_100 : Optimal ⟨3,1,1,by decide,by decide⟩ 9 100 100 15 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid28_100
theorem grid29_50 : Optimal ⟨5,1,1,by decide,by decide⟩ 9 100 50 21 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid29_50
theorem grid29_100 : Optimal ⟨5,1,1,by decide,by decide⟩ 9 100 100 21 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid29_100
theorem grid30_50 : Optimal ⟨1,25,5,by decide,by decide⟩ 1 100 50 61 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid30_50
theorem grid30_100 : Optimal ⟨1,25,5,by decide,by decide⟩ 1 100 100 61 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid30_100
theorem grid31_50 : Optimal ⟨3,25,5,by decide,by decide⟩ 1 100 50 95 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid31_50
theorem grid31_100 : Optimal ⟨3,25,5,by decide,by decide⟩ 1 100 100 95 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid31_100
theorem grid32_50 : Optimal ⟨1,5,1,by decide,by decide⟩ 1 100 50 25 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid32_50
theorem grid32_100 : Optimal ⟨1,5,1,by decide,by decide⟩ 1 100 100 25 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid32_100
theorem grid33_50 : Optimal ⟨3,5,1,by decide,by decide⟩ 1 100 50 73 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid33_50
theorem grid33_100 : Optimal ⟨3,5,1,by decide,by decide⟩ 1 100 100 73 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid33_100
theorem grid34_50 : Optimal ⟨5,5,1,by decide,by decide⟩ 1 100 50 164 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid34_50
theorem grid34_100 : Optimal ⟨5,5,1,by decide,by decide⟩ 1 100 100 164 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid34_100
theorem grid35_50 : Optimal ⟨1,25,5,by decide,by decide⟩ 4 100 50 61 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid35_50
theorem grid35_100 : Optimal ⟨1,25,5,by decide,by decide⟩ 4 100 100 61 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid35_100
theorem grid36_50 : Optimal ⟨3,25,5,by decide,by decide⟩ 4 100 50 93 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid36_50
theorem grid36_100 : Optimal ⟨3,25,5,by decide,by decide⟩ 4 100 100 93 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid36_100
theorem grid37_50 : Optimal ⟨1,5,1,by decide,by decide⟩ 4 100 50 23 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid37_50
theorem grid37_100 : Optimal ⟨1,5,1,by decide,by decide⟩ 4 100 100 23 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid37_100
theorem grid38_50 : Optimal ⟨3,5,1,by decide,by decide⟩ 4 100 50 43 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid38_50
theorem grid38_100 : Optimal ⟨3,5,1,by decide,by decide⟩ 4 100 100 43 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid38_100
theorem grid39_50 : Optimal ⟨5,5,1,by decide,by decide⟩ 4 100 50 63 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid39_50
theorem grid39_100 : Optimal ⟨5,5,1,by decide,by decide⟩ 4 100 100 63 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid39_100
theorem grid40_50 : Optimal ⟨1,25,5,by decide,by decide⟩ 9 100 50 61 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid40_50
theorem grid40_100 : Optimal ⟨1,25,5,by decide,by decide⟩ 9 100 100 61 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid40_100
theorem grid41_50 : Optimal ⟨3,25,5,by decide,by decide⟩ 9 100 50 93 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid41_50
theorem grid41_100 : Optimal ⟨3,25,5,by decide,by decide⟩ 9 100 100 93 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid41_100
theorem grid42_50 : Optimal ⟨1,5,1,by decide,by decide⟩ 9 100 50 23 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid42_50
theorem grid42_100 : Optimal ⟨1,5,1,by decide,by decide⟩ 9 100 100 23 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid42_100
theorem grid43_50 : Optimal ⟨3,5,1,by decide,by decide⟩ 9 100 50 43 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid43_50
theorem grid43_100 : Optimal ⟨3,5,1,by decide,by decide⟩ 9 100 100 43 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid43_100
theorem grid44_50 : Optimal ⟨5,5,1,by decide,by decide⟩ 9 100 50 56 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid44_50
theorem grid44_100 : Optimal ⟨5,5,1,by decide,by decide⟩ 9 100 100 56 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid44_100
theorem grid45_500 : Optimal ⟨1,1,5,by decide,by decide⟩ 1 1000 500 6 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid45_500
theorem grid45_1000 : Optimal ⟨1,1,5,by decide,by decide⟩ 1 1000 1000 6 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid45_1000
theorem grid46_500 : Optimal ⟨3,1,5,by decide,by decide⟩ 1 1000 500 12 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid46_500
theorem grid46_1000 : Optimal ⟨3,1,5,by decide,by decide⟩ 1 1000 1000 12 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid46_1000
theorem grid47_500 : Optimal ⟨5,1,5,by decide,by decide⟩ 1 1000 500 18 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid47_500
theorem grid47_1000 : Optimal ⟨5,1,5,by decide,by decide⟩ 1 1000 1000 18 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid47_1000
theorem grid48_500 : Optimal ⟨15,1,5,by decide,by decide⟩ 1 1000 500 2512 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid48_500
theorem grid48_1000 : Optimal ⟨15,1,5,by decide,by decide⟩ 1 1000 1000 2512 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid48_1000
theorem grid49_500 : Optimal ⟨25,1,5,by decide,by decide⟩ 1 1000 500 7512 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid49_500
theorem grid49_1000 : Optimal ⟨25,1,5,by decide,by decide⟩ 1 1000 1000 7512 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid49_1000
theorem grid50_500 : Optimal ⟨1,1,5,by decide,by decide⟩ 4 1000 500 6 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid50_500
theorem grid50_1000 : Optimal ⟨1,1,5,by decide,by decide⟩ 4 1000 1000 6 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid50_1000
theorem grid51_500 : Optimal ⟨3,1,5,by decide,by decide⟩ 4 1000 500 11 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid51_500
theorem grid51_1000 : Optimal ⟨3,1,5,by decide,by decide⟩ 4 1000 1000 11 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid51_1000
theorem grid52_500 : Optimal ⟨5,1,5,by decide,by decide⟩ 4 1000 500 16 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid52_500
theorem grid52_1000 : Optimal ⟨5,1,5,by decide,by decide⟩ 4 1000 1000 16 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid52_1000
theorem grid53_500 : Optimal ⟨15,1,5,by decide,by decide⟩ 4 1000 500 44 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid53_500
theorem grid53_1000 : Optimal ⟨15,1,5,by decide,by decide⟩ 4 1000 1000 44 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid53_1000
theorem grid54_500 : Optimal ⟨25,1,5,by decide,by decide⟩ 4 1000 500 188 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid54_500
theorem grid54_1000 : Optimal ⟨25,1,5,by decide,by decide⟩ 4 1000 1000 188 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid54_1000
theorem grid55_500 : Optimal ⟨1,1,5,by decide,by decide⟩ 9 1000 500 6 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid55_500
theorem grid55_1000 : Optimal ⟨1,1,5,by decide,by decide⟩ 9 1000 1000 6 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid55_1000
theorem grid56_500 : Optimal ⟨3,1,5,by decide,by decide⟩ 9 1000 500 11 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid56_500
theorem grid56_1000 : Optimal ⟨3,1,5,by decide,by decide⟩ 9 1000 1000 11 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid56_1000
theorem grid57_500 : Optimal ⟨5,1,5,by decide,by decide⟩ 9 1000 500 15 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid57_500
theorem grid57_1000 : Optimal ⟨5,1,5,by decide,by decide⟩ 9 1000 1000 15 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid57_1000
theorem grid58_500 : Optimal ⟨15,1,5,by decide,by decide⟩ 9 1000 500 37 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid58_500
theorem grid58_1000 : Optimal ⟨15,1,5,by decide,by decide⟩ 9 1000 1000 37 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid58_1000
theorem grid59_500 : Optimal ⟨25,1,5,by decide,by decide⟩ 9 1000 500 60 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid59_500
theorem grid59_1000 : Optimal ⟨25,1,5,by decide,by decide⟩ 9 1000 1000 60 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid59_1000
theorem grid60_500 : Optimal ⟨1,5,5,by decide,by decide⟩ 1 1000 500 24 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid60_500
theorem grid60_1000 : Optimal ⟨1,5,5,by decide,by decide⟩ 1 1000 1000 24 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid60_1000
theorem grid61_500 : Optimal ⟨3,5,5,by decide,by decide⟩ 1 1000 500 41 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid61_500
theorem grid61_1000 : Optimal ⟨3,5,5,by decide,by decide⟩ 1 1000 1000 41 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid61_1000
theorem grid62_500 : Optimal ⟨1,1,1,by decide,by decide⟩ 1 1000 500 13 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid62_500
theorem grid62_1000 : Optimal ⟨1,1,1,by decide,by decide⟩ 1 1000 1000 13 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid62_1000
theorem grid63_500 : Optimal ⟨3,1,1,by decide,by decide⟩ 1 1000 500 506 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid63_500
theorem grid63_1000 : Optimal ⟨3,1,1,by decide,by decide⟩ 1 1000 1000 505 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid63_1000
theorem grid64_500 : Optimal ⟨5,1,1,by decide,by decide⟩ 1 1000 500 1504 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid64_500
theorem grid64_1000 : Optimal ⟨5,1,1,by decide,by decide⟩ 1 1000 1000 1504 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid64_1000
theorem grid65_500 : Optimal ⟨1,5,5,by decide,by decide⟩ 4 1000 500 23 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid65_500
theorem grid65_1000 : Optimal ⟨1,5,5,by decide,by decide⟩ 4 1000 1000 23 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid65_1000
theorem grid66_500 : Optimal ⟨3,5,5,by decide,by decide⟩ 4 1000 500 38 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid66_500
theorem grid66_1000 : Optimal ⟨3,5,5,by decide,by decide⟩ 4 1000 1000 38 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid66_1000
theorem grid67_500 : Optimal ⟨1,1,1,by decide,by decide⟩ 4 1000 500 11 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid67_500
theorem grid67_1000 : Optimal ⟨1,1,1,by decide,by decide⟩ 4 1000 1000 11 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid67_1000
theorem grid68_500 : Optimal ⟨3,1,1,by decide,by decide⟩ 4 1000 500 27 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid68_500
theorem grid68_1000 : Optimal ⟨3,1,1,by decide,by decide⟩ 4 1000 1000 27 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid68_1000
theorem grid69_500 : Optimal ⟨5,1,1,by decide,by decide⟩ 4 1000 500 81 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid69_500
theorem grid69_1000 : Optimal ⟨5,1,1,by decide,by decide⟩ 4 1000 1000 81 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid69_1000
theorem grid70_500 : Optimal ⟨1,5,5,by decide,by decide⟩ 9 1000 500 23 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid70_500
theorem grid70_1000 : Optimal ⟨1,5,5,by decide,by decide⟩ 9 1000 1000 23 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid70_1000
theorem grid71_500 : Optimal ⟨3,5,5,by decide,by decide⟩ 9 1000 500 38 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid71_500
theorem grid71_1000 : Optimal ⟨3,5,5,by decide,by decide⟩ 9 1000 1000 38 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid71_1000
theorem grid72_500 : Optimal ⟨1,1,1,by decide,by decide⟩ 9 1000 500 10 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid72_500
theorem grid72_1000 : Optimal ⟨1,1,1,by decide,by decide⟩ 9 1000 1000 10 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid72_1000
theorem grid73_500 : Optimal ⟨3,1,1,by decide,by decide⟩ 9 1000 500 22 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid73_500
theorem grid73_1000 : Optimal ⟨3,1,1,by decide,by decide⟩ 9 1000 1000 22 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid73_1000
theorem grid74_500 : Optimal ⟨5,1,1,by decide,by decide⟩ 9 1000 500 35 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid74_500
theorem grid74_1000 : Optimal ⟨5,1,1,by decide,by decide⟩ 9 1000 1000 35 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid74_1000
theorem grid75_500 : Optimal ⟨1,25,5,by decide,by decide⟩ 1 1000 500 95 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid75_500
theorem grid75_1000 : Optimal ⟨1,25,5,by decide,by decide⟩ 1 1000 1000 95 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid75_1000
theorem grid76_500 : Optimal ⟨3,25,5,by decide,by decide⟩ 1 1000 500 156 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid76_500
theorem grid76_1000 : Optimal ⟨3,25,5,by decide,by decide⟩ 1 1000 1000 156 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid76_1000
theorem grid77_500 : Optimal ⟨1,5,1,by decide,by decide⟩ 1 1000 500 45 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid77_500
theorem grid77_1000 : Optimal ⟨1,5,1,by decide,by decide⟩ 1 1000 1000 45 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid77_1000
theorem grid78_500 : Optimal ⟨3,5,1,by decide,by decide⟩ 1 1000 500 523 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid78_500
theorem grid78_1000 : Optimal ⟨3,5,1,by decide,by decide⟩ 1 1000 1000 523 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid78_1000
theorem grid79_500 : Optimal ⟨5,5,1,by decide,by decide⟩ 1 1000 500 1514 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid79_500
theorem grid79_1000 : Optimal ⟨5,5,1,by decide,by decide⟩ 1 1000 1000 1514 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid79_1000
theorem grid80_500 : Optimal ⟨1,25,5,by decide,by decide⟩ 4 1000 500 94 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid80_500
theorem grid80_1000 : Optimal ⟨1,25,5,by decide,by decide⟩ 4 1000 1000 94 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid80_1000
theorem grid81_500 : Optimal ⟨3,25,5,by decide,by decide⟩ 4 1000 500 149 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid81_500
theorem grid81_1000 : Optimal ⟨3,25,5,by decide,by decide⟩ 4 1000 1000 149 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid81_1000
theorem grid82_500 : Optimal ⟨1,5,1,by decide,by decide⟩ 4 1000 500 39 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid82_500
theorem grid82_1000 : Optimal ⟨1,5,1,by decide,by decide⟩ 4 1000 1000 39 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid82_1000
theorem grid83_500 : Optimal ⟨3,5,1,by decide,by decide⟩ 4 1000 500 87 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid83_500
theorem grid83_1000 : Optimal ⟨3,5,1,by decide,by decide⟩ 4 1000 1000 87 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid83_1000
theorem grid84_500 : Optimal ⟨5,5,1,by decide,by decide⟩ 4 1000 500 182 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid84_500
theorem grid84_1000 : Optimal ⟨5,5,1,by decide,by decide⟩ 4 1000 1000 182 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid84_1000
theorem grid85_500 : Optimal ⟨1,25,5,by decide,by decide⟩ 9 1000 500 94 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid85_500
theorem grid85_1000 : Optimal ⟨1,25,5,by decide,by decide⟩ 9 1000 1000 94 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid85_1000
theorem grid86_500 : Optimal ⟨3,25,5,by decide,by decide⟩ 9 1000 500 149 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid86_500
theorem grid86_1000 : Optimal ⟨3,25,5,by decide,by decide⟩ 9 1000 1000 149 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid86_1000
theorem grid87_500 : Optimal ⟨1,5,1,by decide,by decide⟩ 9 1000 500 39 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid87_500
theorem grid87_1000 : Optimal ⟨1,5,1,by decide,by decide⟩ 9 1000 1000 39 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid87_1000
theorem grid88_500 : Optimal ⟨3,5,1,by decide,by decide⟩ 9 1000 500 76 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid88_500
theorem grid88_1000 : Optimal ⟨3,5,1,by decide,by decide⟩ 9 1000 1000 76 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid88_1000
theorem grid89_500 : Optimal ⟨5,5,1,by decide,by decide⟩ 9 1000 500 113 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid89_500
theorem grid89_1000 : Optimal ⟨5,5,1,by decide,by decide⟩ 9 1000 1000 113 :=
  cert _ _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms grid89_1000
end Grid
