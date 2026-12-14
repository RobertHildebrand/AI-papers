import ElevenFaces

open Set MeasureTheory Function
namespace JointCuts
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem single11_real (i : Fin 18) :
    volume.real (cutRegion (cuts11 i)) = (single11 i : ℝ) := by
  have h := single11_score i
  unfold unionScore at h
  rw [← h]
  congr 1
  ext x
  rw [mem_iUnion]
  constructor
  · exact fun hx => ⟨0,hx⟩
  · rintro ⟨t,ht⟩
    fin_cases t
    exact ht

theorem pair11_real (i j : Fin 18) : unionScore (pair11 i j) =
    volume.real (cutRegion (cuts11 i) ∪ cutRegion (cuts11 j)) := by
  unfold unionScore
  congr 1
  ext x
  rw [mem_iUnion, mem_union]
  constructor
  · rintro ⟨t,ht⟩
    fin_cases t
    · exact Or.inl ht
    · exact Or.inr ht
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

theorem pair11_bound (i j : Fin 18) :
    unionScore (pair11 i j) ≤ (single11 i : ℝ) + (single11 j : ℝ) := by
  rw [pair11_real, ← single11_real, ← single11_real]
  exact measureReal_union_le _ _

theorem pair11_winner {i j : Fin 18}
    (h : 599789/508032000 ≤ unionScore (pair11 i j)) :
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  have conv (x : ℚ) (hx : x < 599789/508032000) : (x : ℝ) < 599789/508032000 := by
    have hcast : (x : ℝ) < ((599789/508032000 : ℚ) : ℝ) := Rat.cast_lt.mpr hx
    norm_num at hcast
    exact hcast
  have small : ∀ a : Fin 18, a ≠ 0 → single11 a ≤ single11 2 := by decide +kernel
  have bound : (single11 2 : ℝ) + (single11 2 : ℝ) < 599789/508032000 := by
    rw [← Rat.cast_add]
    exact conv _ (show single11 2 + single11 2 < 599789/508032000 by decide +kernel)
  have first (a : Fin 18) (ha : 599789/508032000 ≤ unionScore (pair11 0 a)) : a = 2 := by
    have test : ∀ b : Fin 18, b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 10 ∨ b = 14 ∨
        single11 0 + single11 b < 599789/508032000 := by decide +kernel
    rcases test a with rfl|h2|rfl|rfl|rfl|rfl|hh
    · rw [pair11_real, union_self, single11_real] at ha
      have lt : (single11 0 : ℝ) < 599789/508032000 := by
        exact conv _ (show single11 0 < 599789/508032000 by decide +kernel)
      exact (lt.not_ge ha).elim
    · exact h2
    · rw [pair11_score_4] at ha; norm_num at ha
    · rw [pair11_score_6] at ha; norm_num at ha
    · rw [pair11_score_10] at ha; norm_num at ha
    · rw [pair11_score_14] at ha; norm_num at ha
    · have lt : (single11 0 : ℝ) + (single11 a : ℝ) < 599789/508032000 := by
        rw [← Rat.cast_add]
        exact conv _ hh
      exact (lt.not_ge (ha.trans (pair11_bound _ _))).elim
  by_cases hi : i = 0
  · subst i; exact Or.inl ⟨rfl,first j h⟩
  by_cases hj : j = 0
  · subst j
    rw [pair11_real, union_comm, ← pair11_real] at h
    exact Or.inr ⟨first i h,rfl⟩
  exact (bound.not_ge ((h.trans (pair11_bound i j)).trans
    (add_le_add (Rat.cast_le.mpr (small i hi)) (Rat.cast_le.mpr (small j hj))))).elim

theorem eleven_pair_optimal (A : Fin 2 → Fin 10 → ℝ)
    (ha : ∀ i, A i ∈ groupCuts (10 : ZMod (10+1))) :
    unionScore A ≤ 599789/508032000 ∧ (unionScore A = 599789/508032000 ↔
      ∃ σ : Equiv.Perm (Fin 2), A = pair11 0 2 ∘ σ) := by
  let _ : Fact (10+1).Prime := ⟨by decide⟩
  rw [← pair11_score_2]
  refine prime_union_classification (10 : ZMod (10+1)) (by decide) (pair11 0 2)
    (fun i => cuts11_feasible _) ?_ A ha
  intro V hV hge
  obtain ⟨i,hi⟩ := extreme11_subset (hV 0)
  obtain ⟨j,hj⟩ := extreme11_subset (hV 1)
  have eq : V = pair11 i j := by
    funext t
    fin_cases t
    · exact hi.symm
    · exact hj.symm
  rw [pair11_score_2,eq] at hge
  rw [eq]
  rcases pair11_winner hge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Equiv.refl _,rfl⟩
  · refine ⟨Equiv.swap 0 1,?_⟩
    funext t
    fin_cases t <;> rfl


theorem eleven_multipliers :
    multiplierCut 10 0 = cuts11 0 ∧ multiplierCut 9 1 = cuts11 2 := by
  refine ⟨?_,?_⟩ <;> funext i <;> fin_cases i
  · change rampAt 10 0 1 = ((1/10 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 10 0 2 = ((1/5 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 10 0 3 = ((3/10 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 10 0 4 = ((2/5 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 10 0 5 = ((1/2 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 10 0 6 = ((3/5 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 10 0 7 = ((7/10 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 10 0 8 = ((4/5 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 10 0 9 = ((9/10 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 10 0 10 = ((1 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 9 1 2 = ((2/9 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 9 1 4 = ((4/9 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 9 1 6 = ((2/3 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 9 1 8 = ((8/9 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 9 1 10 = ((1/2 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 9 1 1 = ((1/9 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 9 1 3 = ((1/3 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 9 1 5 = ((5/9 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 9 1 7 = ((7/9 : ℚ) : ℝ); norm_num [rampAt]
  · change rampAt 9 1 9 = ((1 : ℚ) : ℝ); norm_num [rampAt]

theorem eleven_single_optimal (A : Fin 1 → Fin 10 → ℝ)
    (ha : ∀ i, A i ∈ groupCuts (10 : ZMod (10+1))) :
    unionScore A ≤ 15625/20575296 ∧ (unionScore A = 15625/20575296 ↔
      ∃ σ : Equiv.Perm (Fin 1), A = (cuts11 ∘ ![0]) ∘ σ) := by
  let _ : Fact (10+1).Prime := ⟨by decide⟩
  have v : single11 0 = 15625/20575296 := by decide +kernel
  have u := single11_score 0
  rw [v] at u
  norm_num at u
  rw [← u]
  refine prime_union_classification (10 : ZMod (10+1)) (by decide) (cuts11 ∘ ![0])
    (fun i => cuts11_feasible _) ?_ A ha
  intro V hV hge
  obtain ⟨i,hi⟩ := extreme11_subset (hV 0)
  have eq : V = cuts11 ∘ ![i] := by
    funext t
    fin_cases t
    exact hi.symm
  rw [eq,single11_score,single11_score] at hge
  have best : ∀ j : Fin 18, single11 0 ≤ single11 j → j = 0 := by decide +kernel
  have e := best i (Rat.cast_le.mp hge)
  subst i
  exact ⟨Equiv.refl _,eq⟩

end JointCuts
