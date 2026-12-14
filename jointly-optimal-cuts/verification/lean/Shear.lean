import Tent
import StandardInputs

open MeasureTheory Set
namespace JointCuts
noncomputable section

variable {k d : ℕ}

def shearRows (A : Fin k → Fin d → ℝ) (i j : Fin d) (r : ℝ) :=
  fun t l => A t l + if l = j then r * A t i else 0

/-- The half of the union with zᵢ ≥ r zⱼ is the inverse image of a
new union under a determinant-one shear. -/
theorem shear_half (A : Fin k → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j)
    (r : ℝ) (hr : 0 < r) :
    volume.real ((⋃ t, cutRegion (A t)) ∩ {z | r*z j ≤ z i}) =
      unionScore (shearRows A i j r) := by
  let f : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  let v : Fin d → ℝ := fun l => if l = i then -r else 0
  let L := LinearMap.transvection f v
  have hd : L.det = 1 := by
    unfold L
    rw [LinearMap.transvection.det, show f v = 0 from ite_eq_right (Ne.symm hij), add_zero]
  have eval (z : Fin d → ℝ) (l) : L z l = z l + if l = i then -(r*z j) else 0 := by
    change z l + z j * (if l = i then -r else 0) = _
    split <;> ring
  have dot (z : Fin d → ℝ) (t) :
      (∑ l, shearRows A i j r t l * L z l) = ∑ l, A t l * z l := by
    simp only [shearRows, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [eval, Ne.symm hij, ite_false, add_zero, mul_add, mul_ite,
      mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have eq : ((⋃ t, cutRegion (A t)) ∩ {z | r*z j ≤ z i}) =
      L ⁻¹' (⋃ t, cutRegion (shearRows A i j r t)) := by
    ext z
    simp only [mem_inter_iff,mem_iUnion,mem_preimage,cutRegion,mem_ofPred_eq,dot]
    constructor
    · rintro ⟨⟨t,hz,ht⟩,h⟩
      refine ⟨t,?_,ht⟩
      intro l
      rw [eval]
      split
      · subst l; linarith
      · simpa using hz l
    · rintro ⟨t,hz,ht⟩
      have hj : 0 ≤ z j := by simpa [eval,Ne.symm hij] using hz j
      have hi : r*z j ≤ z i := by
        have h := hz i
        rw [eval,ite_eq_left (Eq.refl i)] at h
        linarith
      refine ⟨⟨t,?_,ht⟩,hi⟩
      intro l
      by_cases hl : l = i
      · subst l; exact (mul_nonneg hr.le hj).trans hi
      · simpa [eval,hl] using hz l
  rw [eq,measureReal_def,Measure.addHaar_preimage_linearMap volume
    (show L.det ≠ 0 by rw [hd]; norm_num),hd]
  simp [unionScore,measureReal_def]

theorem positive_union_finite (A : Fin k → Fin d → ℝ) (hp : ∀ t l, 0 < A t l) :
    volume (⋃ t, cutRegion (A t)) ≠ ⊤ := by
  have hf (t) : volume (cutRegion (A t)) ≠ ⊤ := by
    by_cases hd : Nonempty (Fin d)
    · obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (A t) Finset.univ_nonempty
      exact cutRegion_finite _ _ _ (hp t j) (fun l => hj l (Finset.mem_univ l))
    · exact cutRegion_finite _ _ 1 one_pos (fun j => (hd ⟨j⟩).elim)
  simpa [selectedUnion] using selectedUnion_finite volume _ hf Finset.univ

/-- A binary subdivision for exact union volume. -/
theorem shear_split (A : Fin k → Fin d → ℝ) (hp : ∀ t l, 0 < A t l)
    (i j : Fin d) (hij : i ≠ j) (r : ℝ) (hr : 0 < r) :
    unionScore A = unionScore (shearRows A i j r) + unionScore (shearRows A j i r⁻¹) := by
  let U := ⋃ t, cutRegion (A t)
  let X := U ∩ {z | r*z j ≤ z i}
  let Y := U ∩ {z | r⁻¹*z i ≤ z j}
  have eq : U = X ∪ Y := by
    ext z
    simp only [X,Y,mem_union,mem_inter_iff,mem_ofPred_eq,inv_mul_le_iff₀ hr]
    exact ⟨fun h => (le_total (r*z j) (z i)).imp (And.intro h) (And.intro h),
      fun h => h.elim And.left And.left⟩
  let f : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i - r • LinearMap.proj j
  have hn : LinearMap.ker f ≠ ⊤ := by
    intro h
    let w : Fin d → ℝ := fun l => if l = i then 1 else 0
    have hw : w ∈ LinearMap.ker f := by rw [h]; trivial
    change w i - r*w j = 0 at hw
    simp [w,Ne.symm hij] at hw
  have hd : AEDisjoint volume X Y := by
    apply measure_mono_null _ (Measure.addHaar_submodule volume _ hn)
    intro z hz
    change z i - r*z j = 0
    exact sub_eq_zero.mpr (le_antisymm ((inv_mul_le_iff₀ hr).mp hz.2.2) hz.1.2)
  have hm : MeasurableSet Y :=
    (MeasurableSet.iUnion fun t => cutRegion_measurable _ (A t)).inter
      (isClosed_le (by fun_prop) (continuous_apply j)).measurableSet
  have hf := positive_union_finite A hp
  rw [← shear_half A i j hij r hr, ← shear_half A j i (Ne.symm hij) _ (inv_pos.mpr hr)]
  change volume.real U = volume.real X + volume.real Y
  rw [eq, measureReal_union₀ hm.nullMeasurableSet hd
    (measure_ne_top_of_subset inter_subset_left hf) (measure_ne_top_of_subset inter_subset_left hf)]

theorem least_row_score (A : Fin k → Fin d → ℝ) (i : Fin k)
    (hp : ∀ j, 0 < A i j) (hm : ∀ t j, A i j ≤ A t j) :
    unionScore A = 1 / ((d.factorial : ℝ) * ∏ j, A i j) := by
  have he : (⋃ t, cutRegion (A t)) = cutRegion (A i) := by
    refine subset_antisymm ?_ (subset_iUnion (fun t => cutRegion (A t)) i)
    intro z hz
    obtain ⟨t,h⟩ := mem_iUnion.mp hz
    exact ⟨h.1, (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hm t j) (h.1 j)).trans h.2⟩
  rw [unionScore, he, simplex_volume _ _ hp]

end
end JointCuts
