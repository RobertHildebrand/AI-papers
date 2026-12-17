import Mathlib.MeasureTheory.Measure.Haar.Unique
import ConeMoment
import JoinBody
open MeasureTheory Set Delta
open scoped Pointwise Topology
noncomputable section
namespace Radial
variable {n : ℕ} {L : Set (V n)} {x z : V n}

def pairWeight (L : Set (V n)) (z x : V n) :=
  (joinBody L).indicator (fun _ => (1:ℝ)) (x,x-z)

lemma join_diff (cv : Convex ℝ L) (hz : 0 ∈ L) {y : V n}
    (p : (x,y) ∈ joinBody L) : x-y ∈ reflectBody L := by
  obtain ⟨t,ht,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩ := (join_mem cv hz).mp p
  have h := (convex_convexHull ℝ (L ∪ -L))
    (subset_convexHull ℝ _ (Or.inl hu : u ∈ L ∪ -L))
    (subset_convexHull ℝ _ (Or.inr (show -v ∈ -L by simpa using hv) : -v ∈ L ∪ -L))
    ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simpa [reflectBody,sub_eq_add_neg] using h

theorem vertical (hc : IsCompact L) (cv : Convex ℝ L) (hz : 0 ∈ L) (hx : x ∈ L) :
    (∫ z in reflectBody L, pairWeight L z x) ≤ (1-small L x)^n * volume.real L := by
  have outside (z : V n) (h : z ∉ reflectBody L) : pairWeight L z x = 0 := by
    apply indicator_of_notMem
    intro p
    exact h (by simpa using join_diff cv hz (show (x,x-z) ∈ joinBody L from p))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero outside]
  let S := (1-small L x) • L
  have cp : IsCompact S := hc.image (show Continuous (fun y : V n => (1-small L x) • y) by fun_prop)
  let f := fun y => (joinBody L).indicator (fun _ => (1:ℝ)) (x,y)
  change (∫ z, f (x-z)) ≤ _
  rw [integral_sub_left_eq_self f volume x,← scaled_real _ (sub_nonneg.mpr (small_mem hc hx).1.2)]
  have H : Integrable (S.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff cp.measurableSet).mpr (integrableOn_const cp.measure_lt_top.ne)
  have eq : (∫ y, S.indicator (fun _ => (1:ℝ)) y) = volume.real S := by
    rw [integral_indicator_const _ cp.measurableSet,smul_eq_mul,mul_one]
  refine le_trans (integral_mono_of_nonneg ?_ H ?_) eq.le
  · exact Filter.Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  apply Filter.Eventually.of_forall
  intro y
  by_cases h : (x,y) ∈ joinBody L
  · simp [f,h,show y ∈ S from join_right cv hz h]
  · simp only [f,indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem diagonal (hc : IsCompact L) (cv : Convex ℝ L) (hz : 0 ∈ L)
    (hk : IsCompact (reflectBody L)) (h : z ∈ reflectBody L) :
    ((1-small (reflectBody L) z)/2)^n * volume.real L ≤ ∫ x in L, pairWeight L z x := by
  let t := (1-small (reflectBody L) z)/2
  obtain ⟨a,ha⟩ := join_tile cv hz hk h
  let g := (t • L).indicator (fun _ => (1:ℝ))
  have ms : MeasurableSet (t • L) :=
    (hc.image (show Continuous (fun y : V n => t • y) by fun_prop)).measurableSet
  have eq : (∫ x in L, g (x-a)) = t^n * volume.real L := by
    have outside (x : V n) (hx : x ∉ L) : g (x-a) = 0 :=
      indicator_of_notMem (fun h' => hx (join_left cv hz (ha x h'))) _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero outside,integral_sub_right_eq_self]
    unfold g
    rw [integral_indicator_const _ ms,smul_eq_mul,mul_one,scaled_real t
      (div_nonneg (sub_nonneg.mpr (small_mem hk h).1.2) (by norm_num))]
  let : IsFiniteMeasure (volume.restrict L) := ⟨by simp [hc.measure_lt_top]⟩
  have HI : Integrable (pairWeight L z) (volume.restrict L) :=
    (integrable_const (1:ℝ)).indicator
      ((show Continuous (fun x : V n => (x,x-z)) by fun_prop).measurable
        (join_compact hc cv hz).measurableSet)
  refine eq.ge.trans (integral_mono_of_nonneg ?_ HI ?_)
  · exact Filter.Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  apply Filter.Eventually.of_forall
  intro x
  by_cases p : x-a ∈ t • L
  · simp [g,p,pairWeight,ha x p]
  · simp only [g,indicator_of_notMem p]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

#print axioms diagonal
#print axioms vertical
end Radial
