import SevenVolumes
import Multipliers

open Set MeasureTheory Function
namespace JointCuts
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def covered7 {k : ℕ} (I J : Fin k → Fin 4) : Prop := ∀ i, ∃ j, I i = J j

instance {k : ℕ} (I J : Fin k → Fin 4) : Decidable (covered7 I J) := by
  unfold covered7
  infer_instance

theorem score7_mono {k : ℕ} (I J : Fin k → Fin 4) (h : covered7 I J) :
    unionScore (sevenVertices ∘ I) ≤ unionScore (sevenVertices ∘ J) := by
  let _ : Fact (6+1).Prime := ⟨by decide⟩
  apply measureReal_mono _ (group_union_finite (b := (6 : ZMod (6+1))) (by decide)
    (B := sevenVertices ∘ J) (fun i => seven_vertices_feasible _))
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := h i
  exact mem_iUnion.mpr ⟨j,by simpa only [comp_apply,hj] using hi⟩

theorem seven_transfer {k : ℕ} [NeZero k] (C : Fin k → Fin 4) (hc : Injective C)
    (v : ℝ) (hv : unionScore (sevenVertices ∘ C) = v)
    (ht : ∀ I : Fin k → Fin 4, covered7 C I ∨ unionScore (sevenVertices ∘ I) < v)
    (A : Fin k → Fin 6 → ℝ) (ha : ∀ i, A i ∈ groupCuts (6 : ZMod (6+1))) :
    unionScore A ≤ v ∧ (unionScore A = v ↔
      ∃ σ : Equiv.Perm (Fin k), A = (sevenVertices ∘ C) ∘ σ) := by
  let _ : Fact (6+1).Prime := ⟨by decide⟩
  rw [← hv]
  refine prime_union_classification (6 : ZMod (6+1)) (by decide) (sevenVertices ∘ C)
    (fun i => seven_vertices_feasible _) ?_ A ha
  intro V hV hge
  rw [seven_vertex_set] at hV
  choose I hI using (fun i => show ∃ j, sevenVertices j = V i from hV i)
  have eq : sevenVertices ∘ I = V := funext hI
  rw [hv,← eq] at hge
  obtain (win|lose) := ht I
  · choose g hg using win
    have hinj : Injective g := fun i j hij =>
      hc ((hg i).trans ((congrArg I hij).trans (hg j).symm))
    let e := Equiv.ofBijective g ⟨hinj,Finite.surjective_of_injective hinj⟩
    refine ⟨e.symm,?_⟩
    rw [← eq]
    funext i
    exact congrArg sevenVertices ((congrArg I (e.apply_symm_apply i)).symm.trans (hg (e.symm i)).symm)
  · exact (lose.not_ge hge).elim

theorem seven_pair_optimal
    (A : Fin 2 → Fin 6 → ℝ) (ha : ∀ i, A i ∈ groupCuts (6 : ZMod (6+1))) :
    unionScore A ≤ 277/2160 ∧ (unionScore A = 277/2160 ↔
      ∃ σ : Equiv.Perm (Fin 2), A = (sevenVertices ∘ ![0,1]) ∘ σ) := by
  refine seven_transfer (![0,1] : Fin 2 → Fin 4) ?_ _ score7_01 ?_ A ha
  · change ∀ ⦃i j : Fin 2⦄, (![0,1] : Fin 2 → Fin 4) i = ![0,1] j → i = j
    decide +kernel
  intro I
  have cases7 : ∀ a b : Fin 4,
      covered7 ![0,1] (![a,b]) ∨
      covered7 (![a,b]) ![0,2] ∨
      covered7 (![a,b]) ![0,3] ∨
      covered7 (![a,b]) ![1,2] ∨
      covered7 (![a,b]) ![1,3] ∨
      covered7 (![a,b]) ![2,3] := by decide +kernel
  have h := cases7 (I 0) (I 1)
  rw [show ![I 0,I 1] = I by funext i; fin_cases i <;> rfl] at h
  rcases h with h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr ((score7_mono _ _ h).trans_lt (by rw [score7_02]; norm_num))
  · exact Or.inr ((score7_mono _ _ h).trans_lt (by rw [score7_03]; norm_num))
  · exact Or.inr ((score7_mono _ _ h).trans_lt (by rw [score7_12]; norm_num))
  · exact Or.inr ((score7_mono _ _ h).trans_lt (by rw [score7_13]; norm_num))
  · exact Or.inr ((score7_mono _ _ h).trans_lt (by rw [score7_23]; norm_num))

theorem seven_triple_optimal
    (A : Fin 3 → Fin 6 → ℝ) (ha : ∀ i, A i ∈ groupCuts (6 : ZMod (6+1))) :
    unionScore A ≤ 17/108 ∧ (unionScore A = 17/108 ↔
      ∃ σ : Equiv.Perm (Fin 3), A = (sevenVertices ∘ ![0,1,2]) ∘ σ) := by
  refine seven_transfer (![0,1,2] : Fin 3 → Fin 4) ?_ _ score7_012 ?_ A ha
  · change ∀ ⦃i j : Fin 3⦄, (![0,1,2] : Fin 3 → Fin 4) i = ![0,1,2] j → i = j
    decide +kernel
  intro I
  have cases7 : ∀ a b c : Fin 4,
      covered7 ![0,1,2] (![a,b,c]) ∨
      covered7 (![a,b,c]) ![0,1,3] ∨
      covered7 (![a,b,c]) ![0,2,3] ∨
      covered7 (![a,b,c]) ![1,2,3] := by decide +kernel
  have h := cases7 (I 0) (I 1) (I 2)
  rw [show ![I 0,I 1,I 2] = I by funext i; fin_cases i <;> rfl] at h
  rcases h with h|h|h|h
  · exact Or.inl h
  · exact Or.inr ((score7_mono _ _ h).trans_lt (by rw [score7_013]; norm_num))
  · exact Or.inr ((score7_mono _ _ h).trans_lt (by rw [score7_023]; norm_num))
  · exact Or.inr ((score7_mono _ _ h).trans_lt (by rw [score7_123]; norm_num))


theorem seven_multipliers :
    multiplierCut 6 0 = sevenVertices 0 ∧ multiplierCut 5 1 = sevenVertices 1 ∧
    multiplierCut 4 2 = sevenVertices 2 := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i
  · change rampAt 6 0 1 = 1/6; norm_num [rampAt]
  · change rampAt 6 0 2 = 1/3; norm_num [rampAt]
  · change rampAt 6 0 3 = 1/2; norm_num [rampAt]
  · change rampAt 6 0 4 = 1-(1/3); norm_num [rampAt]
  · change rampAt 6 0 5 = 1-(1/6); norm_num [rampAt]
  · change rampAt 6 0 6 = 1; norm_num [rampAt]
  · change rampAt 5 1 2 = 2/5; norm_num [rampAt]
  · change rampAt 5 1 4 = 4/5; norm_num [rampAt]
  · change rampAt 5 1 6 = 1/2; norm_num [rampAt]
  · change rampAt 5 1 1 = 1-(4/5); norm_num [rampAt]
  · change rampAt 5 1 3 = 1-(2/5); norm_num [rampAt]
  · change rampAt 5 1 5 = 1; norm_num [rampAt]
  · change rampAt 4 2 3 = 3/4; norm_num [rampAt]
  · change rampAt 4 2 6 = 1/3; norm_num [rampAt]
  · change rampAt 4 2 2 = 1/2; norm_num [rampAt]
  · change rampAt 4 2 5 = 1-(1/3); norm_num [rampAt]
  · change rampAt 4 2 1 = 1-(3/4); norm_num [rampAt]
  · change rampAt 4 2 4 = 1; norm_num [rampAt]

theorem seven_four_volume : unionScore sevenVertices = 59/360 := by
  have h : sevenVertices ∘ (![0,1,2,3] : Fin 4 → Fin 4) = sevenVertices := by
    funext i
    fin_cases i <;> rfl
  simpa only [h] using score7_0123

theorem seven_saturated_value {k : ℕ} (A : Fin k → Fin 6 → ℝ)
    (ha : ∀ i, A i ∈ groupCuts (6 : ZMod (6+1))) :
    unionScore A ≤ 59/360 ∧ (unionScore A = 59/360 ↔ range sevenVertices ⊆ range A) := by
  simpa only [seven_four_volume] using seven_optimal_iff A ha

theorem score7_0 :
    unionScore (sevenVertices ∘ (![0] : Fin 1 → Fin 4)) = 9/100 := by
  have hv := seven_check (![0] : Fin 1 → Fin 4) (.leaf 0) (9/100) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

theorem score7_1 :
    unionScore (sevenVertices ∘ (![1] : Fin 1 → Fin 4)) = 125/1728 := by
  have hv := seven_check (![1] : Fin 1 → Fin 4) (.leaf 0) (125/1728) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

theorem score7_2 :
    unionScore (sevenVertices ∘ (![2] : Fin 1 → Fin 4)) = 1/15 := by
  have hv := seven_check (![2] : Fin 1 → Fin 4) (.leaf 0) (1/15) (by decide +kernel)
  norm_num at hv ⊢
  exact hv

theorem score7_3 :
    unionScore (sevenVertices ∘ (![3] : Fin 1 → Fin 4)) = 128/2025 := by
  have hv := seven_check (![3] : Fin 1 → Fin 4) (.leaf 0) (128/2025) (by decide +kernel)
  norm_num at hv ⊢
  exact hv


theorem seven_single_optimal
    (A : Fin 1 → Fin 6 → ℝ) (ha : ∀ i, A i ∈ groupCuts (6 : ZMod (6+1))) :
    unionScore A ≤ 9/100 ∧ (unionScore A = 9/100 ↔
      ∃ σ : Equiv.Perm (Fin 1), A = (sevenVertices ∘ ![0]) ∘ σ) := by
  refine seven_transfer (![0] : Fin 1 → Fin 4) (fun _ _ _ => Subsingleton.elim _ _) _
    score7_0 ?_ A ha
  intro I
  have cases7 : ∀ a : Fin 4, covered7 ![0] ![a] ∨ covered7 ![a] ![1] ∨
      covered7 ![a] ![2] ∨ covered7 ![a] ![3] := by decide +kernel
  have h := cases7 (I 0)
  rw [show ![I 0] = I by funext i; fin_cases i <;> rfl] at h
  rcases h with h|h|h|h
  · exact Or.inl h
  · exact Or.inr ((score7_mono _ _ h).trans_lt (by rw [score7_1]; norm_num))
  · exact Or.inr ((score7_mono _ _ h).trans_lt (by rw [score7_2]; norm_num))
  · exact Or.inr ((score7_mono _ _ h).trans_lt (by rw [score7_3]; norm_num))

end JointCuts
