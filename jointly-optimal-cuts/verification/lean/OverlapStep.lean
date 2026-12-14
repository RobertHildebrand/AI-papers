import OptimalStep
import Shear
open MeasureTheory Set Function
namespace JointCuts
variable {k d : ℕ}

/-- The gain from one row is bounded below by its volume less the pairwise
intersections with the retained rows. No independence assumption is needed. -/
theorem union_gain_from_pairs (C : Fin (k+1) → Fin d → ℝ) (i : Fin (k+1))
    (hp : ∀ t j, 0 < C t j) :
    volume.real (cutRegion (C i)) -
        (∑ j, volume.real (cutRegion (C (i.succAbove j)) ∩ cutRegion (C i))) ≤
      unionScore C - unionScore (C ∘ i.succAbove) := by
  let U := ⋃ j, cutRegion ((C ∘ i.succAbove) j)
  have hf := positive_union_finite C hp
  rw [delete_union C i] at hf
  have he := measureReal_union_add_inter (cutRegion_measurable _ (C i))
    (measure_ne_top_of_subset subset_union_left hf) (measure_ne_top_of_subset subset_union_right hf)
  have hu : volume.real (U ∩ cutRegion (C i)) ≤
      ∑ j, volume.real (cutRegion (C (i.succAbove j)) ∩ cutRegion (C i)) := by
    unfold U
    rw [iUnion_inter]
    exact measureReal_iUnion_fintype_le _
  unfold unionScore
  rw [delete_union C i]
  unfold U at hu
  linarith

/-- Apply at any budget, in particular with k = 2 or 3. Only the previous
upper bound and singleton and pair estimates enter the hypotheses. -/
theorem prime_overlap_step [Fact (d+1).Prime] (b : ZMod (d+1)) (hb : b ≠ 0)
    (C : Fin (k+1) → Fin d → ℝ) (hc : ∀ i, C i ∈ groupCuts b) (i : Fin (k+1))
    (hprev : ∀ B : Fin k → Fin d → ℝ, (∀ j, B j ∈ extremePoints ℝ (groupCuts b)) →
      unionScore B ≤ unionScore (C ∘ i.succAbove))
    (M : ℝ) (hm : 0 ≤ M)
    (hout : ∀ a ∈ extremePoints ℝ (groupCuts b), a ∉ range C → volume.real (cutRegion a) ≤ M)
    (loss : Fin k → ℝ)
    (hpair : ∀ j, volume.real (cutRegion (C (i.succAbove j)) ∩ cutRegion (C i)) ≤ loss j)
    (hmargin : M + ∑ j, loss j < volume.real (cutRegion (C i)))
    (A : Fin (k+1) → Fin d → ℝ) (ha : ∀ j, A j ∈ groupCuts b) :
    unionScore A ≤ unionScore C ∧
      (unionScore A = unionScore C ↔ ∃ σ : Equiv.Perm (Fin (k+1)), A = C ∘ σ) := by
  have h := union_gain_from_pairs C i (fun t => groupCuts_positive b hb _ (hc t))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpair j)
  have gain : M < unionScore C - unionScore (C ∘ i.succAbove) := by linarith
  exact prime_optimal_step b hb C hc _ hprev (by linarith)
    (fun a ea na => (hout a ea na).trans_lt gain) A ha

end JointCuts
