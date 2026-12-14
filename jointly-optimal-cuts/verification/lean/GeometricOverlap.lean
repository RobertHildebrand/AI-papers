import StandardInputs

open MeasureTheory
namespace JointCuts

/-- Each separated coordinate supplies one factor of decay in the actual intersection volume. -/
theorem geometric_overlap {d : ℕ} (a b : Fin d → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (T : Finset (Fin d)) (η : ℝ)
    (hT : ∀ i ∈ T, 2 * Real.sqrt (a i * b i) / (a i + b i) ≤ η) :
    volume.real (cutRegion a ∩ cutRegion b) ≤
      Real.sqrt (volume.real (cutRegion a) * volume.real (cutRegion b)) * η^T.card := by
  let c := fun i => (a i + b i)/2
  let f := fun i => Real.sqrt (a i * b i) / c i
  have hc (i) : 0 < c i := half_pos (add_pos (ha i) (hb i))
  have hfn (i) : 0 ≤ f i := div_nonneg (Real.sqrt_nonneg _) (hc i).le
  have eq (i) : f i = 2 * Real.sqrt (a i * b i) / (a i + b i) := by
    unfold f c
    rw [div_div_eq_mul_div, mul_comm]
  have hprod := product_overlap_bound Finset.univ T (Finset.subset_univ _) f η
    (fun i _ => hfn i) (fun i _ => (eq i).trans_le (overlap_factor_le_one _ _ (ha i) (hb i)))
    (fun i hi => (eq i).trans_le (hT i hi))
  have hf : volume (cutRegion c) ≠ ⊤ := by
    have hpos : 0 < volume.real (cutRegion c) := by
      rw [simplex_volume _ c hc]
      exact one_div_pos.mpr (mul_pos (by positivity) (Finset.prod_pos (fun i _ => hc i)))
    intro ht
    simp [measureReal_def, ht] at hpos
  apply (measureReal_mono (intersection_subset_average a b) hf).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _))
  rw [simplex_volume _ c hc, simplex_volume _ a ha, simplex_volume _ b hb]
  have pa := Finset.prod_pos (s := Finset.univ) (fun i _ => ha i)
  have pb := Finset.prod_pos (s := Finset.univ) (fun i _ => hb i)
  have pc := Finset.prod_pos (s := Finset.univ) (fun i _ => hc i)
  have pf := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hfn i)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Finset.prod_pow]
  have sq (i) : f i ^ 2 = (a i * b i) / c i ^ 2 := by
    unfold f
    rw [div_pow, Real.sq_sqrt (mul_pos (ha i) (hb i)).le]
  simp only [sq, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Finset.prod_pow]
  field_simp
  norm_num

end JointCuts
