import Saturation

open MeasureTheory Set Function
namespace JointCuts

variable {d k : ℕ} [Fact (d+1).Prime]

/-- Every omitted extreme row strictly improves the actual real union score. -/
theorem omitted_extreme_gain {b : ZMod (d+1)} (hb : b ≠ 0)
    (B : Fin k → Fin d → ℝ) (hB : ∀ i, B i ∈ groupCuts b)
    (a : Fin d → ℝ) (ha : a ∈ extremePoints ℝ (groupCuts b)) (hn : a ∉ range B) :
    unionScore B < unionScore (Fin.cons a B : Fin (k+1) → Fin d → ℝ) := by
  have sub : range B ⊆ groupCuts b \ {a} := by
    rintro _ ⟨i,rfl⟩
    exact ⟨hB i, fun he => hn ⟨i,he⟩⟩
  have hout := ((groupCuts_convex b).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp ha).2
  have gain := (group_gain_iff hb ha.1 hB).mpr (fun hm => hout (convexHull_mono sub hm))
  have hd : 0 < d := by have := (Fact.out : (d+1).Prime).two_le; omega
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have hf := cutRegion_finite d a (a j) (groupCuts_positive b hb a ha.1 j)
    (fun l => hj l (Finset.mem_univ l))
  have hy : MeasurableSet (⋃ i, cutRegion (B i)) := MeasurableSet.iUnion (fun i => cutRegion_measurable _ _)
  have pos : 0 < volume.real (cutRegion a \ ⋃ i, cutRegion (B i)) :=
    ENNReal.toReal_pos gain.ne' (measure_ne_top_of_subset sdiff_subset hf)
  rw [measureReal_sdiff' hy hf (group_union_finite hb hB)] at pos
  unfold unionScore
  rw [Set.iUnion_fin_add_one_eq_iUnion_succ (fun i : Fin (k+1) =>
    cutRegion ((Fin.cons a B : Fin (k+1) → Fin d → ℝ) i))]
  simpa [Function.comp_def] using sub_pos.mp pos

/-- Given k+1 distinct extreme rows, some feasible (k+1)-tuple strictly
beats every feasible k-tuple. No finite enumeration hypothesis is needed. -/
theorem strict_budget_growth [NeZero k] {b : ZMod (d+1)} (hb : b ≠ 0)
    (E : Fin (k+1) → Fin d → ℝ) (hi : Injective E)
    (he : ∀ i, E i ∈ extremePoints ℝ (groupCuts b)) :
    ∃ A : Fin (k+1) → Fin d → ℝ, (∀ i, A i ∈ groupCuts b) ∧
      ∀ B : Fin k → Fin d → ℝ, (∀ i, B i ∈ groupCuts b) → unionScore B < unionScore A := by
  obtain ⟨C,hC,hm⟩ := prime_extreme_optimum k b hb
  have ex : ∃ i, E i ∉ range C := by
    by_contra! ht
    choose f hf using (fun i => show ∃ j, C j = E i from ht i)
    have hfi : Injective f := fun i j hij =>
      hi ((hf i).symm.trans ((congrArg C hij).trans (hf j)))
    have := Fintype.card_le_of_injective f hfi
    simp at this
  obtain ⟨i,hi'⟩ := ex
  refine ⟨Fin.cons (E i) C, ?_, fun B hB => (hm B hB).trans_lt
    (omitted_extreme_gain hb C (fun j => (hC j).1) _ (he i) hi')⟩
  intro j
  cases j using Fin.cases with
  | zero => simpa using (he i).1
  | succ l => simpa using (hC l).1

end JointCuts
