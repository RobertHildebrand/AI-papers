import Scale
open MeasureTheory Set Delta
open scoped Pointwise Topology
noncomputable section
namespace Radial
variable {n : ℕ} {K : Set (V n)}

lemma scaled_real (s : ℝ) (hs : 0 ≤ s) (K : Set (V n)) :
    volume.real (s • K) = s^n * volume.real K := by
  rw [Measure.real_def,Measure.addHaar_smul_of_nonneg _ hs,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs _)]
  simp [V,Measure.real_def]

theorem cone_moment (hK : IsCompact K) (cv : Convex ℝ K) (h0 : 0 ∈ K) (j : ℕ) :
    (∫ x in K, (1-small K x)^j) = volume.real K / ((n+j).choose j : ℝ) := by
  classical
  cases j with
  | zero => simp
  | succ j =>
    let μ : Measure (V n) := volume.restrict K
    let ν : Measure ℝ := volume.restrict (Ioc 0 1)
    let : IsFiniteMeasure μ := ⟨by simp [μ,hK.measure_lt_top]⟩
    let f := fun (x : V n) (s : ℝ) => (graphScale K).indicator
      (fun p => (j+1:ℝ)*(1-p.2)^j) (x,s)
    have H : Integrable (Function.uncurry f) (μ.prod ν) := by
      have h : Integrable (fun s : ℝ => (j+1:ℝ)*(1-s)^j) ν :=
        (show Continuous (fun s : ℝ => (j+1:ℝ)*(1-s)^j) by fun_prop).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      exact (h.comp_snd μ).indicator (graph_compact hK).measurableSet
    calc
      _ = ∫ x, ∫ s, f x s ∂ν ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        obtain ⟨ha,hb⟩ := small_mem hK hx
        rw [← slice _ ha.1 ha.2 j]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have iff : (x,s) ∈ graphScale K ↔ small K x ≤ s :=
          ⟨fun p => small_le p.1 p.2,fun p => ⟨⟨hs.1.le,hs.2⟩,scale_mono cv h0 ha.1 p hb⟩⟩
        simp [f,Set.indicator,iff]
      _ = ∫ s, ∫ x, f x s ∂μ ∂ν := integral_integral_swap H
      _ = ∫ s in Ioc (0:ℝ) 1, (volume.real K * (j+1:ℝ)) * (s^n*(1-s)^j) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have eq : (fun x => f x s) = (s • K).indicator
            (fun _ => (j+1:ℝ)*(1-s)^j) := by
          ext x
          simp [f,Set.indicator,graphScale,hs.1.le,hs.2]
        have ms : MeasurableSet (s • K) := (hK.image (show Continuous (fun x : V n => s • x) by fun_prop)).measurableSet
        have sub : s • K ⊆ K := by simpa using scale_mono cv h0 hs.1.le hs.2
        rw [eq,integral_indicator_const _ ms,smul_eq_mul]
        unfold μ
        rw [Measure.real_def,Measure.restrict_apply ms,inter_eq_left.mpr sub,← Measure.real_def,
          scaled_real s hs.1.le]
        ring
      _ = _ := by
        rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one, mul_assoc]
        change volume.real K * ((j+1:ℝ)*beta n j) = _
        rw [beta_exact, Nat.add_assoc]
        ring
#print axioms cone_moment
end Radial
