import Profile
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open MeasureTheory Set Delta
noncomputable section
namespace Radial
variable {n : ℕ} {K L : Set (V n)}

/-- The volume of L intersected with its reflection about c. -/
def overlap (L : Set (V n)) (c : V n) :=
  ∫ x in L, L.indicator (fun _ => (1:ℝ)) ((2:ℝ) • c - x)

theorem supply (hK : IsCompact K) (cv : Convex ℝ K) (hL : IsCompact L) (sub : L ⊆ K) :
    Integrable (overlap L) (volume.restrict K) ∧
    (∫ c in K, overlap L c) = (volume.real L)^2 / 2^n := by
  let μ : Measure (V n) := volume.restrict K
  let ν : Measure (V n) := volume.restrict L
  let : IsFiniteMeasure μ := ⟨by simp [μ,hK.measure_lt_top]⟩
  let : IsFiniteMeasure ν := ⟨by simp [ν,hL.measure_lt_top]⟩
  let I := L.indicator (fun _ => (1:ℝ))
  let f := fun c x : V n => I ((2:ℝ) • c - x)
  have H : Integrable (Function.uncurry f) (μ.prod ν) := by
    let S := {p : V n × V n | (2:ℝ) • p.1 - p.2 ∈ L}
    have hs : MeasurableSet S := (show Continuous (fun p : V n × V n =>
      (2:ℝ) • p.1 - p.2) by fun_prop).measurable hL.measurableSet
    exact (integrable_const (1:ℝ)).indicator hs
  refine ⟨H.integral_prod_left,?_⟩
  have inner (x : V n) (hx : x ∈ L) :
      (∫ c, f c x ∂μ) = (2^n:ℝ)⁻¹ * volume.real L := by
    have outside (c : V n) (hc : c ∉ K) : f c x = 0 := by
      apply indicator_of_notMem
      intro h
      have hc' := cv (sub hx) (sub h) (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      apply hc
      convert hc' using 1
      ext i
      simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    change (∫ c in K, f c x) = _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero outside]
    unfold f
    rw [Measure.integral_comp_smul_of_nonneg volume (fun y => I (y-x)) 2 (hR := by norm_num),
      integral_sub_right_eq_self]
    unfold I
    rw [integral_indicator_const _ hL.measurableSet]
    simp [V]
  change (∫ c, ∫ x, f c x ∂ν ∂μ) = _
  rw [integral_integral_swap H]
  have eq : (fun x => ∫ c, f c x ∂μ) =ᵐ[ν] fun _ => (2^n:ℝ)⁻¹*volume.real L := by
    filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
    exact inner x hx
  rw [integral_congr_ae eq]
  unfold ν
  rw [setIntegral_const,smul_eq_mul]
  ring
#print axioms supply
end Radial
