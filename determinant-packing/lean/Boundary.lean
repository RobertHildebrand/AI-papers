import Signed
import Mathlib.Analysis.Convex.Measure
open MeasureTheory Delta Set Matrix
noncomputable section
namespace Radial
variable {n : ℕ}

theorem dual_volume (S : Set (V n)) :
    volume.real (dualSet S) = volume.real (strictDual S) := by
  have cv : Convex ℝ (strictDual S) := by
    intro x hx y hy r s hr hs eq d hd
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact combine (hx d hd) (hy d hd) hr hs eq
  have inc : dualSet S ⊆ closure (strictDual S) := by
    intro v hv
    have seg : openSegment ℝ 0 v ⊆ strictDual S := by
      rintro _ ⟨r,s,hr,hs,eq,rfl⟩ d hd
      rw [smul_zero,zero_add,dotProduct_smul,smul_eq_mul,abs_mul,abs_of_pos hs]
      exact (mul_le_of_le_one_right hs.le (hv d hd)).trans_lt (by linarith)
    exact closure_mono seg (segment_subset_closure_openSegment (right_mem_segment ..))
  unfold Measure.real
  congr 1
  apply le_antisymm
  · have sub : closure (strictDual S) ⊆ strictDual S ∪ frontier (strictDual S) := by
      intro v hv
      by_cases h : v ∈ strictDual S
      · exact Or.inl h
      exact Or.inr ⟨hv,fun hc => h (interior_subset hc)⟩
    exact (measure_mono (inc.trans sub)).trans
      ((measure_union_le _ _).trans_eq (by rw [cv.addHaar_frontier volume,add_zero]))
  · exact measure_mono (show strictDual S ⊆ dualSet S from fun _ h d hd => (h d hd).le)

#print axioms dual_volume
end Radial
