import FiniteGeometry
import Greedy

open MeasureTheory Set Filter
open scoped Pointwise ENNReal
namespace JointCuts
noncomputable section

variable {k d : ℕ} [NeZero k]

def positiveTuples (k d : ℕ) : Set (Fin k → Fin d → ℝ) := {A | ∀ i j, 0 < A i j}

def unionScore (A : Fin k → Fin d → ℝ) : ℝ :=
  volume.real (⋃ i, cutRegion (A i))

/-- Maximum positive slack, extended by zero off the orthant. -/
def tent (A : Fin k → Fin d → ℝ) : (Fin d → ℝ) → ℝ :=
  (Ici 0).indicator (fun z => Finset.univ.sup' Finset.univ_nonempty
    (fun i => max 0 (1 - ∑ j, A i j * z j)))

theorem tent_nonneg (A : Fin k → Fin d → ℝ) (z : Fin d → ℝ) : 0 ≤ tent A z := by
  by_cases h : z ∈ Ici (0 : Fin d → ℝ)
  · rw [tent, indicator_of_mem h, Finset.le_sup'_iff]
    exact ⟨0, Finset.mem_univ _, le_max_left _ _⟩
  · rw [tent, indicator_of_notMem h]

theorem tent_level (A : Fin k → Fin d → ℝ) (z : Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    t ≤ tent A z ↔ (∀ j, 0 ≤ z j) ∧ ∃ i, (∑ j, A i j * z j) ≤ 1-t := by
  by_cases hz : z ∈ Ici (0 : Fin d → ℝ)
  · rw [tent, indicator_of_mem hz, Finset.le_sup'_iff]
    have h : ∀ j, 0 ≤ z j := hz
    simp only [h, implies_true, true_and, Finset.mem_univ, le_max_iff, not_le.mpr ht,
      false_or]
    exact exists_congr fun i => by constructor <;> intro <;> linarith
  · have h : ¬∀ j, 0 ≤ z j := hz
    simp [tent, indicator_of_notMem hz, h, not_le.mpr ht]

theorem tent_dilation (A : Fin k → Fin d → ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    {z | t ≤ tent A z} = (1-t) • (⋃ i, cutRegion (A i)) := by
  have hp := sub_pos.mpr ht'
  ext z
  change t ≤ tent A z ↔ ∃ y ∈ ⋃ i, cutRegion (A i), (1-t) • y = z
  rw [tent_level A z ht]
  constructor
  · rintro ⟨hz,i,hi⟩
    refine ⟨fun j => z j / (1-t), mem_iUnion.mpr ⟨i, fun j => div_nonneg (hz j) hp.le, ?_⟩, ?_⟩
    · simp only [← mul_div_assoc, ← Finset.sum_div, div_le_iff₀ hp, one_mul, hi]
    · funext j
      exact mul_div_cancel₀ _ hp.ne'
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    refine ⟨fun j => mul_nonneg hp.le (hi.1 j), i, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (A i _) (1-t), ← Finset.mul_sum]
    exact mul_le_of_le_one_right hp.le hi.2

theorem tent_bounds (A : Fin k → Fin d → ℝ) (hA : A ∈ positiveTuples k d)
    (z : Fin d → ℝ) :
    tent A z ≤ (⋃ i, cutRegion (A i)).indicator (fun _ => (1 : ℝ)) z := by
  rcases (tent_nonneg A z).eq_or_lt with he|hp
  · rw [← he]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  obtain ⟨hz,i,hi⟩ := (tent_level A z hp).mp le_rfl
  have hm : z ∈ ⋃ i, cutRegion (A i) := mem_iUnion.mpr ⟨i,hz,by linarith⟩
  rw [indicator_of_mem hm]
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun j _ => mul_nonneg (hA i j).le (hz j))
  linarith

theorem tent_integrable (A : Fin k → Fin d → ℝ) (hA : A ∈ positiveTuples k d) :
    Integrable (tent A) := by
  have hf (i) : volume (cutRegion (A i)) ≠ ⊤ := by
    by_cases hd : Nonempty (Fin d)
    · obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (A i) Finset.univ_nonempty
      exact cutRegion_finite _ _ _ (hA i j) (fun l => hj l (Finset.mem_univ l))
    · exact cutRegion_finite _ _ 1 one_pos (fun j => (hd ⟨j⟩).elim)
  have hu : volume (⋃ i, cutRegion (A i)) ≠ ⊤ := by
    simpa [selectedUnion] using selectedUnion_finite volume _ hf Finset.univ
  have hi : Integrable ((⋃ i, cutRegion (A i)).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff (MeasurableSet.iUnion fun i => cutRegion_measurable _ _)).mpr
      (integrableOn_const hu)
  apply hi.mono'
  · have hc := Continuous.finset_sup'_apply (f := fun i (z : Fin d → ℝ) =>
        max 0 (1 - ∑ j, A i j * z j)) Finset.univ_nonempty (by intros; fun_prop)
    exact (hc.measurable.indicator measurableSet_Ici).aestronglyMeasurable
  · exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (tent_nonneg A z)]
      exact tent_bounds A hA z

/-- Cavalieri's principle applied to the maximum positive slack. -/
theorem tent_integral (A : Fin k → Fin d → ℝ) (hA : A ∈ positiveTuples k d) :
    (∫ z, tent A z) = unionScore A / (d+1 : ℝ) := by
  have hb (z) : tent A z ≤ 1 := by
    apply (tent_bounds A hA z).trans
    simp only [indicator]; split <;> norm_num
  rw [(tent_integrable A hA).integral_eq_integral_Ioc_meas_le
    (Eventually.of_forall (tent_nonneg A)) (Eventually.of_forall hb)]
  trans ∫ t in Ioc (0:ℝ) 1, (1-t)^d * unionScore A
  · apply setIntegral_congr_ae measurableSet_Ioc
    filter_upwards [volume.ae_ne (1:ℝ)] with t ht h
    have hlt := lt_of_le_of_ne h.2 ht
    rw [tent_dilation A h.1 hlt, measureReal_def,
      Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr h.2), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr h.2) _)]
    simp [unionScore, measureReal_def]
  · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^d) 1, sub_self, sub_zero, integral_pow]
    simp [div_eq_mul_inv, mul_comm]

/-- Every affine slack is bounded by the maximum positive slack on the orthant. -/
theorem slack_le_tent (A : Fin k → Fin d → ℝ) (z : Fin d → ℝ) (hz : 0 ≤ z) (i : Fin k) :
    1 - ∑ j, A i j * z j ≤ tent A z := by
  rw [tent, indicator_of_mem (show z ∈ Ici 0 from hz), Finset.le_sup'_iff]
  exact ⟨i, Finset.mem_univ _, le_max_right _ _⟩

theorem tent_convex (A B : Fin k → Fin d → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (z : Fin d → ℝ) :
    tent (a • A + b • B) z ≤ a * tent A z + b * tent B z := by
  have hn := add_nonneg (mul_nonneg ha (tent_nonneg A z)) (mul_nonneg hb (tent_nonneg B z))
  rcases (tent_nonneg (a • A + b • B) z).eq_or_lt with he|hp
  · exact he.symm.trans_le hn
  obtain ⟨hz,i,hi⟩ := (tent_level _ _ hp).mp le_rfl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum] at hi
  linarith [mul_le_mul_of_nonneg_left (slack_le_tent A z hz i) ha,
    mul_le_mul_of_nonneg_left (slack_le_tent B z hz i) hb]

theorem positiveTuples_convex (k d : ℕ) : Convex ℝ (positiveTuples k d) := by
  intro A hA B hB a b ha hb hab i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with he|hp
  · have eb : b = 1 := by linarith
    simpa [← he, eb] using hB i j
  exact add_pos_of_pos_of_nonneg (mul_pos hp (hA i j)) (mul_nonneg hb (hB i j).le)

/-- Joint convexity of actual union volume. No angular parameterization is needed. -/
theorem unionScore_convex (k d : ℕ) [NeZero k] :
    ConvexOn ℝ (positiveTuples k d) unionScore := by
  refine ⟨positiveTuples_convex k d, ?_⟩
  intro A hA B hB a b ha hb hab
  have hC := positiveTuples_convex k d hA hB ha hb hab
  have ia := (tent_integrable A hA).const_mul a
  have ib := (tent_integrable B hB).const_mul b
  have bound := integral_mono (tent_integrable _ hC) (ia.add ib)
    (show tent (a • A + b • B) ≤ (fun z => a * tent A z) + (fun z => b * tent B z)
      from tent_convex A B a b ha hb hab)
  change (∫ z, tent (a • A + b • B) z) ≤ ∫ z, a * tent A z + b * tent B z at bound
  rw [integral_add ia ib, integral_const_mul, integral_const_mul,
    tent_integral _ hC, tent_integral _ hA, tent_integral _ hB,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div] at bound
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < d+1)).mp bound

theorem unionScore_continuous (k d : ℕ) [NeZero k] :
    ContinuousOn unionScore (positiveTuples k d) := by
  apply (unionScore_convex k d).continuousOn
  have h (i : Fin k) (j : Fin d) : IsOpen {A : Fin k → Fin d → ℝ | 0 < A i j} :=
    isOpen_lt continuous_const (by fun_prop)
  simpa only [positiveTuples, Set.ofPred_forall] using
    isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (h i))

end
end JointCuts
