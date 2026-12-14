import PairThreshold
import RampFeasible

open MeasureTheory Set
namespace JointCuts
noncomputable section

theorem first_multiplier (d : ℕ) : multiplierCut d 0 = firstRow d := by
  funext i
  have e : ((↑(0+1 : ℕ) : ZMod (d+0+1)) * residue i).val = i.val+1 := by
    rw [show (↑(0+1 : ℕ) : ZMod (d+0+1)) = 1 by norm_num,one_mul,residue,
        ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  rw [multiplierCut,e,rampAt,ite_eq_left (show i.val+1 ≤ d by omega)]
  rfl

def leadingPair (n : ℕ) : Fin 2 → Fin (n+1) → ℝ :=
  ![firstRow (n+1), multiplierCut n 1]

theorem leadingPair_feasible (n : ℕ) (hn : 0 < n) (i : Fin 2) :
    leadingPair n i ∈ groupCuts (↑(n+1 : ℕ) : ZMod (n+1+1)) := by
  fin_cases i
  · change firstRow (n+1) ∈ _
    rw [← first_multiplier]
    exact multiplier_feasible (n+1) 0 (by omega)
  · exact multiplier_feasible n 1 hn

theorem leadingPair_gain (n : ℕ) (hn : 59 ≤ n) [Fact (n+1+1).Prime] :
    firstVolume (n+1) + 7/10 * firstVolume (n+1) < unionScore (leadingPair n) := by
  have eq : (⋃ i, cutRegion (leadingPair n i)) =
      cutRegion (firstRow (n+1)) ∪ cutRegion (multiplierCut n 1) := by
    ext x
    rw [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
  have hf := positive_union_finite (leadingPair n) (fun i =>
    groupCuts_positive (↑(n+1 : ℕ) : ZMod (n+1+1)) (residue_ne (d := n+1) ⟨n,by omega⟩)
      _ (leadingPair_feasible n (by omega) i))
  rw [eq] at hf
  unfold unionScore
  rw [eq, ← measureReal_add_sdiff (cutRegion_measurable _ _)
    (measure_ne_top_of_subset subset_union_left hf) (measure_ne_top_of_subset subset_union_right hf)]
  exact add_lt_add_right (second_cut_gain n hn) _

/-- For all primes q=n+2 ≥ 61 only an outside singleton bound remains. -/
theorem large_pair_from_outside (n : ℕ) (hn : 59 ≤ n) [Fact (n+1+1).Prime]
    (hout : ∀ a ∈ extremePoints ℝ (groupCuts (↑(n+1 : ℕ) : ZMod (n+1+1))),
      a ∉ range (leadingPair n) → volume.real (cutRegion a) ≤ 7/10 * firstVolume (n+1))
    (A : Fin 2 → Fin (n+1) → ℝ)
    (ha : ∀ i, A i ∈ groupCuts (↑(n+1 : ℕ) : ZMod (n+1+1))) :
    unionScore A ≤ unionScore (leadingPair n) ∧
    (unionScore A = unionScore (leadingPair n) ↔
      ∃ σ : Equiv.Perm (Fin 2), A = leadingPair n ∘ σ) := by
  have hg := firstVolume_pos (n+1)
  have gain := leadingPair_gain n hn
  refine prime_optimal_step (k := 1) (↑(n+1 : ℕ) : ZMod (n+1+1))
    (residue_ne (d := n+1) ⟨n,by omega⟩) (leadingPair n) (leadingPair_feasible n (by omega))
    (firstVolume (n+1)) ?_ (by linarith) ?_ A ha
  · intro B hB
    have eq : (⋃ i, cutRegion (B i)) = cutRegion (B 0) := by
      ext x
      rw [mem_iUnion]
      exact ⟨fun ⟨i,h⟩ => by rwa [Subsingleton.elim i 0] at h, fun h => ⟨0,h⟩⟩
    unfold unionScore
    rw [eq]
    by_cases hi : B 0 ∈ range (leadingPair n)
    · obtain ⟨i,hi⟩ := hi
      rw [← hi]
      fin_cases i
      · exact le_rfl
      · exact (div_le_one hg).mp (second_ratio_upper n (by omega))
    exact (hout _ (hB 0) hi).trans (by linarith)
  · intro a hea ho
    linarith [hout a hea ho]
end
end JointCuts
