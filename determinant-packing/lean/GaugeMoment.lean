import BetaMoment
open MeasureTheory Set Filter Delta
open scoped Pointwise Topology
noncomputable section
namespace Radial
variable {n : ℕ} {K : Set (V n)}

theorem section_volume (hK : IsCompact K) (cv : Convex ℝ K) (h0 : K ∈ 𝓝 0)
    (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    (volume.restrict K).real {x | gauge K x ≤ s} = s^n * volume.real K := by
  have rule (x : V n) : gauge K x ≤ 1 ↔ x ∈ K := by
    rw [gauge_le_one_iff_mem_closure cv h0,hK.isClosed.closure_eq]
  have eq : {x | gauge K x ≤ s} ∩ K = s • K := by
    ext x
    constructor
    · intro h
      refine ⟨s⁻¹ • x,(rule _).mp ?_,smul_inv_smul₀ hs.1.ne' x⟩
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hs.1.le),smul_eq_mul,
        inv_mul_le_iff₀ hs.1,mul_one]
      exact h.1
    · rintro ⟨y,hy,rfl⟩
      have H : gauge K (s • y) ≤ s := by
        rw [gauge_smul_of_nonneg hs.1.le, smul_eq_mul]
        exact mul_le_of_le_one_right hs.1.le ((rule y).mpr hy)
      exact ⟨H,(rule _).mp (H.trans hs.2)⟩
  rw [Measure.real_def,Measure.restrict_apply
    (measurableSet_le (continuous_gauge cv h0).measurable measurable_const),eq,
    Measure.addHaar_smul_of_nonneg _ hs.1.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs.1.le _)]
  simp [V,Measure.real_def]

lemma slice (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (j : ℕ) :
    (∫ s in Ioc (0:ℝ) 1, if a ≤ s then (j+1:ℝ)*(1-s)^j else 0) = (1-a)^(j+1) := by
  have E : (fun s : ℝ => if a ≤ s then (j+1:ℝ)*(1-s)^j else 0) =
      (Ici a).indicator (fun s => (j+1:ℝ)*(1-s)^j) := by ext; simp [Set.indicator]
  rw [E,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  have ae : (Ici a ∩ Ioc (0:ℝ) 1 : Set ℝ) =ᵐ[volume] (Ioc a 1 : Set ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr (show volume ({a} : Set ℝ) = 0 from Real.volume_singleton)] with s hs
    simp only [mem_compl_iff,mem_singleton_iff] at hs
    apply propext
    change (a ≤ s ∧ 0 < s ∧ s ≤ 1) ↔ a < s ∧ s ≤ 1
    constructor
    · exact fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hs),h.2.2⟩
    · exact fun h => ⟨h.1.le,ha.trans_lt h.1,h.2⟩
  rw [Measure.restrict_congr_set ae,← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left (fun x => x^j),
    integral_pow]
  simp only [sub_self,zero_pow (Nat.succ_ne_zero _),sub_zero]
  field_simp

theorem moment (hK : IsCompact K) (cv : Convex ℝ K) (h0 : K ∈ 𝓝 0) (j : ℕ) :
    (∫ x in K, (1-gauge K x)^j) = volume.real K / ((n+j).choose j : ℝ) := by
  cases j with
  | zero => simp
  | succ j =>
    let μ : Measure (V n) := volume.restrict K
    let ν : Measure ℝ := volume.restrict (Ioc 0 1)
    let : IsFiniteMeasure μ := ⟨by simp [μ,hK.measure_lt_top]⟩
    let f := fun (x : V n) (s : ℝ) => if gauge K x ≤ s then (j+1:ℝ)*(1-s)^j else 0
    have H : Integrable (Function.uncurry f) (μ.prod ν) := by
      have h : Integrable (fun s : ℝ => (j+1:ℝ)*(1-s)^j) ν :=
        (show Continuous (fun s : ℝ => (j+1:ℝ)*(1-s)^j) by fun_prop).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have m := measurableSet_le ((continuous_gauge cv h0).measurable.comp
        (measurable_fst (β := ℝ))) measurable_snd
      exact (h.comp_snd μ).indicator m
    calc
      _ = ∫ x, ∫ s, f x s ∂ν ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        exact (slice _ (gauge_nonneg _) (gauge_le_one_of_mem hx) j).symm
      _ = ∫ s, ∫ x, f x s ∂μ ∂ν := integral_integral_swap H
      _ = ∫ s in Ioc (0:ℝ) 1, (volume.real K * (j+1:ℝ)) * (s^n*(1-s)^j) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have eq : (fun x => f x s) = ({x | gauge K x ≤ s} : Set (V n)).indicator
            (fun _ => (j+1:ℝ)*(1-s)^j) := by ext; simp [f,Set.indicator]
        rw [eq,integral_indicator_const _
          (measurableSet_le (continuous_gauge cv h0).measurable measurable_const)]
        unfold μ
        rw [section_volume hK cv h0 s hs,smul_eq_mul]
        ring
      _ = _ := by
        rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one, mul_assoc]
        change volume.real K * ((j+1:ℝ)*beta n j) = _
        rw [beta_exact, Nat.add_assoc]
        ring
#print axioms section_volume
#print axioms moment
end Radial
