import Sections
import Mathlib.Analysis.Convex.Measure
open MeasureTheory Set Delta
open scoped Pointwise Topology
noncomputable section
namespace Radial
variable {n m : ℕ} {L : Set (V n)}

lemma reflect_pos (hc : IsCompact L) (cv : Convex ℝ L) (hz : 0 ∈ L)
    (hint : reflectBody L ∈ 𝓝 0) : 0 < volume.real L := by
  let Q := affineSpan ℝ L
  have sub : reflectBody L ⊆ (Q : Set (V n)) := by
    apply convexHull_min _ Q.convex
    rintro x (h|h)
    · exact subset_affineSpan ℝ L h
    have h0 : (0:V n) ∈ Q := subset_affineSpan ℝ L hz
    have hx : -x ∈ Q := subset_affineSpan ℝ L h
    simpa using Q.smul_vsub_vadd_mem (-1:ℝ) hx h0 h0
  have top : affineSpan ℝ (reflectBody L) = ⊤ :=
    (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mp
      ⟨0,mem_interior_iff_mem_nhds.mpr hint⟩
  have eq : Q = ⊤ := top_unique (top ▸ (affineSpan_le.mpr sub : affineSpan ℝ (reflectBody L) ≤ Q))
  obtain ⟨x,hx⟩ := cv.interior_nonempty_iff_affineSpan_eq_top.mpr eq
  exact ENNReal.toReal_pos (volume.measure_pos_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp hx)).ne' hc.measure_lt_top.ne

theorem reflected_volume (hc : IsCompact L) (cv : Convex ℝ L) (hz : 0 ∈ L)
    (hk : IsCompact (reflectBody L)) (hint : reflectBody L ∈ 𝓝 0) :
    volume.real (reflectBody L) ≤ 2^n * volume.real L := by
  let K := reflectBody L
  have ck : Convex ℝ K := convex_convexHull ℝ _
  have pos := reflect_pos hc cv hz hint
  let μ := volume.restrict K
  let ν := volume.restrict L
  let : IsFiniteMeasure μ := ⟨by simp [μ,K,hk.measure_lt_top]⟩
  let : IsFiniteMeasure ν := ⟨by simp [ν,hc.measure_lt_top]⟩
  have hi : Integrable (Function.uncurry (pairWeight L)) (μ.prod ν) :=
    (integrable_const (1:ℝ)).indicator ((show Continuous
      (fun p : V n × V n => (p.2,p.2-p.1)) by fun_prop).measurable (join_compact hc cv hz).measurableSet)
  have bin : 0 < ((n+n).choose n:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : n ≤ n+n)
  have int : Integrable (fun x => (1-small L x)^n * volume.real L) ν := by
    by_contra h
    have e := integral_undef h
    unfold ν at e
    rw [integral_mul_const,cone_moment hc cv hz] at e
    exact (by positivity : 0 < volume.real L / ((n+n).choose n:ℝ) * volume.real L).ne' e
  have H : (∫ z in K, ((1-small K z)/2)^n * volume.real L) ≤
      ∫ x in L, (1-small L x)^n * volume.real L := by
    calc
      _ ≤ ∫ z, ∫ x, pairWeight L z x ∂ν ∂μ := by
        apply integral_mono_of_nonneg _ hi.integral_prod_left
        · filter_upwards [ae_restrict_mem hk.measurableSet] with z h
          exact diagonal hc cv hz hk h
        · filter_upwards [ae_restrict_mem hk.measurableSet] with z h
          have h' : 0 ≤ 1-small K z := sub_nonneg.mpr (small_mem hk h).1.2
          change 0 ≤ ((1-small K z)/2)^n * volume.real L
          positivity
      _ = ∫ x, ∫ z, pairWeight L z x ∂μ ∂ν := integral_integral_swap hi
      _ ≤ _ := by
        apply integral_mono_of_nonneg _ int
        · filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
          exact vertical hc cv hz hx
        · exact Filter.Eventually.of_forall fun x =>
            integral_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  simp_rw [div_pow] at H
  rw [integral_mul_const,integral_div,integral_mul_const,
    cone_moment hk ck (mem_of_mem_nhds hint),cone_moment hc cv hz] at H
  have e := le_of_mul_le_mul_right H pos
  field_simp at e
  exact e.trans_eq (by ring)

theorem signed_reflection (a : Fin m → V n) (rank : ∃ f, (rows a f).det ≠ 0) :
    volume.real (signed a) ≤ 2^n * volume.real (convexHull ℝ (insert 0 (range a))) := by
  let L := convexHull ℝ (insert 0 (range a))
  have sub : L ⊆ signed a := convexHull_mono (insert_subset_insert subset_union_left)
  have hz : 0 ∈ L := subset_convexHull ℝ _ (Or.inl rfl)
  have eq : signed a = reflectBody L := by
    apply Subset.antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      apply Subset.trans _ (subset_convexHull ℝ _)
      rintro _ (rfl|⟨i,rfl⟩|⟨i,rfl⟩)
      · exact Or.inl hz
      · exact Or.inl (subset_convexHull ℝ _ (Or.inr ⟨i,rfl⟩))
      · exact Or.inr (by simpa using (show a i ∈ L from subset_convexHull ℝ _ (Or.inr ⟨i,rfl⟩)))
    apply convexHull_min _ (signed_cv a)
    rintro x (h|h)
    · exact sub h
    simpa using signed_symm a (-x) (sub h)
  rw [eq]
  exact reflected_volume (((finite_range a).insert 0).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) hz (eq ▸ signed_compact a) (eq ▸ signed_nhds a rank)
#print axioms reflected_volume
#print axioms signed_reflection
end Radial
