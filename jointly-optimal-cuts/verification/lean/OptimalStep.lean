import Classification
import Saturation
open Set Function MeasureTheory
namespace JointCuts
variable {k d : ℕ}

/-- Delete any one coordinate, even if the same row occurs twice. -/
theorem delete_union (A : Fin (k+1) → Fin d → ℝ) (i : Fin (k+1)) :
    (⋃ j, cutRegion (A j)) =
      (⋃ j, cutRegion ((A ∘ i.succAbove) j)) ∪ cutRegion (A i) := by
  ext x
  simp only [mem_iUnion, mem_union, comp_apply]
  constructor
  · rintro ⟨j,h⟩
    by_cases hj : j = i
    · subst j; exact Or.inr h
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    exact Or.inl ⟨l,h⟩
  · rintro (⟨j,h⟩|h)
    · exact ⟨_,h⟩
    · exact ⟨i,h⟩

/-- A strict gain over the previous budget exceeding each outside extreme
volume gives the complete equality classification, including nonextreme rows. -/
theorem prime_optimal_step [Fact (d+1).Prime] (b : ZMod (d+1)) (hb : b ≠ 0)
    (C : Fin (k+1) → Fin d → ℝ) (hc : ∀ i, C i ∈ groupCuts b)
    (v : ℝ) (hprev : ∀ B : Fin k → Fin d → ℝ,
      (∀ i, B i ∈ extremePoints ℝ (groupCuts b)) → unionScore B ≤ v)
    (hgain : v < unionScore C)
    (hout : ∀ a ∈ extremePoints ℝ (groupCuts b), a ∉ range C →
      volume.real (cutRegion a) < unionScore C - v)
    (A : Fin (k+1) → Fin d → ℝ) (ha : ∀ i, A i ∈ groupCuts b) :
    unionScore A ≤ unionScore C ∧
      (unionScore A = unionScore C ↔ ∃ σ : Equiv.Perm (Fin (k+1)), A = C ∘ σ) := by
  refine prime_union_classification b hb C hc ?_ A ha
  intro V hV hv
  have base (i : Fin (k+1)) := hprev (V ∘ i.succAbove) (fun j => hV _)
  have inside (i) : V i ∈ range C := by
    by_contra ho
    have hu : unionScore V ≤ unionScore (V ∘ i.succAbove) + volume.real (cutRegion (V i)) := by
      unfold unionScore
      rw [delete_union V i]
      exact measureReal_union_le _ _
    linarith [base i,hout _ (hV i) ho]
  have inj : Injective V := by
    intro i j he
    by_contra hne
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    have hs : cutRegion (V i) ⊆ ⋃ t, cutRegion ((V ∘ i.succAbove) t) := by
      rw [he,← hl]
      exact subset_iUnion (fun t => cutRegion ((V ∘ i.succAbove) t)) l
    have eq : unionScore V = unionScore (V ∘ i.succAbove) := by
      unfold unionScore
      rw [delete_union V i, union_eq_self_of_subset_right hs]
    exact hgain.not_ge (hv.trans (eq.le.trans (base i)))
  choose f hf using (fun i => show ∃ j, C j = V i from inside i)
  have fi : Injective f := fun i j e => inj ((hf i).symm.trans ((congrArg C e).trans (hf j)))
  exact ⟨Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩,funext fun i => (hf i).symm⟩
end JointCuts
