import Greedy

open MeasureTheory
namespace JointCuts

/-- For every budget, deletion bounds all competitors except the proposed set.
The index type is the candidate family itself. -/
theorem augmentation_bound {ι X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : ι → Set X) (A S : Finset ι) (hcard : S.card = A.card + 1)
    (M : ℝ) (hm : 0 ≤ M) (hout : ∀ i ∉ S, μ.real (Q i) ≤ M)
    (hopt : ∀ B : Finset ι, B.card ≤ A.card →
      μ.real (selectedUnion Q B) ≤ μ.real (selectedUnion Q A))
    (B : Finset ι) (hb : B.card ≤ S.card) (hne : B ≠ S) :
    μ.real (selectedUnion Q B) ≤ μ.real (selectedUnion Q A) + M := by
  classical
  by_cases h : B ⊆ S
  · have lt := Finset.card_lt_card (show B ⊂ S from ⟨h, fun t => hne (Finset.Subset.antisymm h t)⟩)
    exact (hopt B (by omega)).trans (le_add_of_nonneg_right hm)
  obtain ⟨i,hi,ho⟩ := Finset.not_subset.mp h
  have eq : selectedUnion Q B = selectedUnion Q (B.erase i) ∪ Q i := by
    ext x
    simp only [selectedUnion, Set.mem_iUnion, Set.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨j,hj,hx⟩
      by_cases he : j = i
      · subst j; exact Or.inr hx
      · exact Or.inl ⟨j,⟨he,hj⟩,hx⟩
    · rintro (⟨j,⟨_,hj⟩,hx⟩|hx)
      · exact ⟨j,hj,hx⟩
      · exact ⟨i,hi,hx⟩
  rw [eq]
  exact (measureReal_union_le _ _).trans (add_le_add
    (hopt _ (by rw [Finset.card_erase_of_mem hi]; omega)) (hout i ho))

end JointCuts
