import FiniteGeometry
import LiteratureReduction
import Overlap
import Products

open MeasureTheory Set
namespace JointCuts

/-- Standard simplex-volume formula, specialized to positive axis-intercept simplices. -/
def SimplexVolumeInput : Prop := ∀ (d : ℕ) (a : Fin d → ℝ),
  (∀ i, 0 < a i) → volume.real (cutRegion a) = 1/((d.factorial : ℝ)*∏ i, a i)

/-- Strict Karamata specialized to log, with increasing-coordinate convention.
Equality of log sums for sorted vectors implies equality of the vectors. -/
def StrictLogMajorizationInput : Prop := ∀ (n : ℕ) (a b : Fin n → ℝ),
  (∀ i, 0 < a i) → (∀ i, 0 < b i) → Monotone a → Monotone b →
  (∀ k : Fin n, ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), b i ≤
    ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), a i) →
  (∑ i, a i) = (∑ i, b i) →
  (∑ i, Real.log (b i)) ≤ (∑ i, Real.log (a i)) ∧
  ((∑ i, Real.log (a i)) = (∑ i, Real.log (b i)) → a = b)

/-- Finite-dimensional Bauer maximum principle. -/
def BauerMaximumInput : Prop := ∀ (d : ℕ) (P : Set (Fin d → ℝ))
  (F : (Fin d → ℝ) → ℝ), P.Nonempty → IsCompact P → Convex ℝ P →
  ContinuousOn F P → ConvexOn ℝ P F →
  ∃ x ∈ extremePoints ℝ P, ∀ y ∈ P, F y ≤ F x

/-- Actual integer-group validity in finite residue coordinates. -/
def ValidProfile (q b : ℕ) (p : ℕ → ℝ) : Prop :=
  ∀ y : Fin q → ℕ,
    (∑ i, (y i : ZMod q)*(i.val : ZMod q)) = (b : ZMod q) →
    1 ≤ ∑ i, p i.val*(y i : ℝ)

def MinimalValidProfile (q b : ℕ) (p : ℕ → ℝ) : Prop :=
  (∀ i, i < q → 0 ≤ p i) ∧ ValidProfile q b p ∧
  ∀ r : ℕ → ℝ, (∀ i, i < q → 0 ≤ r i) → ValidProfile q b r →
    (∀ i, i < q → r i ≤ p i) → ∀ i, i < q → r i = p i

/-- Gomory--Johnson characterization, restricted to the finite prime model. -/
def MinimalityInput : Prop := ∀ q b, q.Prime → 0 < b → b < q →
  ∀ p, MinimalValidProfile q b p ↔ FiniteMinimalProfile q b p

/-- Standard left-grid quadrature estimate for bounded-variation functions.
Measurability/integrability and the variation bound are explicit. -/
def BVQuadratureInput : Prop := ∀ (f : ℝ → ℝ) (V : ℝ), 0 ≤ V →
  IntegrableOn f (Set.Icc 0 1) → eVariationOn f (Set.Icc 0 1) ≤ ENNReal.ofReal V →
  ∀ q : ℕ, 0 < q →
    |(∑ i ∈ Finset.range q, f ((i : ℝ)/q))/(q : ℝ) -
      ∫ x in Set.Icc (0 : ℝ) 1, f x| ≤ V/(q : ℝ)

/-- Explicit optional literature assumptions; none is a globally declared axiom. -/
structure StandardInputs : Prop where
  simplex : SimplexVolumeInput
  majorization : StrictLogMajorizationInput
  bauer : BauerMaximumInput
  minimality : MinimalityInput
  rearrangement : BCDSZRearrangement
  quadrature : BVQuadratureInput


/-- The maximizers form a compact extreme subset, even when they are not convex. -/
theorem bauer_maximum : BauerMaximumInput := by
  intro d P F hn hc _ hcont hconv
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn hn hcont
  let S := P ∩ F ⁻¹' {F u}
  have hs : IsCompact S := hc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton) inter_subset_left
  have he : IsExtreme ℝ P S := by
    refine ⟨inter_subset_left, ?_⟩
    rintro x hx y hy z hz ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hx, show F x = F u from (hm hx).antisymm ?_⟩
    have hz' : F (a • x + b • y) = F u := hz.2
    have h := hconv.2 hx hy ha.le hb.le hab
    rw [hz', smul_eq_mul, smul_eq_mul] at h
    apply le_of_mul_le_mul_left _ ha
    nlinarith [mul_le_mul_of_nonneg_left (hm hy) hb.le,
      congrArg (fun t : ℝ => t * F u) hab]
  obtain ⟨x, hx⟩ := hs.extremePoints_nonempty ⟨u, hu, rfl⟩
  refine ⟨x, he.extremePoints_subset_extremePoints hx, ?_⟩
  intro y hy
  exact (hm hy).trans_eq (show F x = F u from hx.1.2).symm


/-- Slice the weighted simplex at coordinate zero and integrate the remaining power. -/
theorem simplex_volume : SimplexVolumeInput := by
  intro d
  induction d with
  | zero =>
    intro a _
    have h : cutRegion a = univ := by ext z; simp [cutRegion]
    rw [h, measureReal_def, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
    simp
  | succ n ih =>
    intro a ha
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    let S := e ⁻¹' cutRegion a
    have hm := cutRegion_measurable _ a
    have hs : MeasurableSet S := e.measurable hm
    have he : (volume.prod volume) S = volume (cutRegion a) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.measure_preimage
        hm.nullMeasurableSet
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    have hf : (volume.prod volume) S ≠ ⊤ := by
      rw [he]
      exact cutRegion_finite _ a (a i) (ha i) (fun j => hi j (Finset.mem_univ _))
    have hint : Integrable (S.indicator (1 : ℝ × (Fin n → ℝ) → ℝ)) (volume.prod volume) :=
      (integrable_indicator_iff hs).mpr (integrableOn_const hf)
    have mem (x : ℝ) (z : Fin n → ℝ) :
        (x,z) ∈ S ↔ (0 ≤ x ∧ ∀ j, 0 ≤ z j) ∧
          a 0 * x + ∑ j, a j.succ * z j ≤ 1 := by
      simp [S, e, cutRegion, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.insertNthEquiv]
    have h0 := ha 0
    let D := (n.factorial : ℝ) * ∏ j : Fin n, a j.succ
    rw [show volume.real (cutRegion a) = (volume.prod volume).real S by
          rw [measureReal_def, measureReal_def, he], ← integral_indicator_one hs,
        integral_prod _ hint]
    trans ∫ x : ℝ, (Ico 0 (1 / a 0)).indicator (fun t => (1-a 0*t)^n / D) x
    · apply integral_congr_ae
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) (1 / a 0)] with x hx
      by_cases h : x ∈ Ico 0 (1 / a 0)
      · rw [indicator_of_mem h]
        have ht : 0 < 1-a 0*x := sub_pos.mpr ((lt_div_iff₀' h0).mp h.2)
        let b : Fin n → ℝ := fun j => a j.succ / (1-a 0*x)
        have hb : ∀ j, 0 < b j := fun j => div_pos (ha _) ht
        have eq : (fun z : Fin n → ℝ => S.indicator (1 : ℝ × (Fin n → ℝ) → ℝ) (x,z)) =
            (cutRegion b).indicator 1 := by
          funext z
          have iff : (x,z) ∈ S ↔ z ∈ cutRegion b := by
            rw [mem]
            simp only [cutRegion, mem_ofPred_eq, h.1, true_and, b, div_mul_eq_mul_div,
              ← Finset.sum_div, div_le_iff₀ ht, one_mul]
            exact and_congr_right fun _ => by constructor <;> intro <;> linarith
          by_cases hz : z ∈ cutRegion b
          · rw [indicator_of_mem (iff.mpr hz), indicator_of_mem hz]; rfl
          · rw [indicator_of_notMem (mt iff.mp hz), indicator_of_notMem hz]
        rw [eq, integral_indicator_one (cutRegion_measurable _ b), ih b hb]
        simp only [D, b, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← mul_div_assoc, div_div_eq_mul_div, one_mul]
      · rw [indicator_of_notMem h]
        have out (z : Fin n → ℝ) : (x,z) ∉ S := by
          rw [mem]
          rintro ⟨⟨hp,hz⟩,hle⟩
          have hn := Finset.sum_nonneg (s := Finset.univ)
            (fun j _ => mul_nonneg (ha (Fin.succ j)).le (hz j))
          exact h ⟨hp, lt_of_le_of_ne ((le_div_iff₀' h0).mpr (by linarith)) hx⟩
        simp [indicator_of_notMem (out _)]
    · rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 1 / a 0),
          intervalIntegral.integral_div,
          intervalIntegral.integral_comp_sub_mul (fun x : ℝ => x^n) h0.ne' 1,
          mul_one_div_cancel h0.ne', sub_self, mul_zero, sub_zero, integral_pow,
          Fin.prod_univ_succ, Nat.factorial_succ]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, smul_eq_mul,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, D, div_eq_mul_inv, mul_inv_rev]
      ring

/-- Summation by parts for nonnegative decreasing weights and nonnegative prefixes. -/
theorem prefix_weighted_nonneg {n : ℕ} (x : Fin n → ℝ) (s : Finset (Fin n))
    (w : Fin n → ℝ) (hw : Antitone w) (hn : ∀ i ∈ s, 0 ≤ w i)
    (hp : ∀ k ∈ s, 0 ≤ ∑ i ∈ s.filter (fun i => i ≤ k), x i) :
    0 ≤ ∑ i ∈ s, x i * w i := by
  induction s using Finset.induction_on_max generalizing w with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h => (lt_irrefl a) (hmax a h)
    have hall : 0 ≤ ∑ i ∈ insert a s, x i := by
      have h := hp a (Finset.mem_insert_self _ _)
      rw [Finset.filter_true_of_mem (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact le_rfl
        · exact (hmax i hi).le)] at h
      exact h
    have hrest := ih (fun i => w i - w a)
      (fun _ _ hij => sub_le_sub (hw hij) le_rfl)
      (fun i hi => sub_nonneg.mpr (hw (hmax i hi).le)) (by
        intro k hk
        simpa [Finset.filter_insert, not_le.mpr (hmax k hk)] using
          hp k (Finset.mem_insert_of_mem hk))
    have hbase := mul_nonneg hall (hn a (Finset.mem_insert_self _ _))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hrest
    rw [Finset.sum_insert ha, add_mul] at hbase
    rw [Finset.sum_insert ha]
    linarith

/-- Strict logarithmic majorization by tangent lines, including tied coordinates. -/
theorem strict_log_majorization : StrictLogMajorizationInput := by
  intro n a b ha hb hma _hmb hp _ht
  have hw := prefix_weighted_nonneg (fun i => a i - b i) Finset.univ
    (fun i => (a i)⁻¹) (fun i j hij => by simpa only [one_div] using one_div_le_one_div_of_le (ha i) (hma hij))
    (fun i _ => (inv_pos.mpr (ha i)).le) (by
      intro k _
      rw [Finset.sum_sub_distrib]
      exact sub_nonneg.mpr (hp k))
  have ident (i : Fin n) : (a i - b i) * (a i)⁻¹ = 1 - b i / a i := by
    rw [sub_mul, mul_inv_cancel₀ (ha i).ne', div_eq_mul_inv]
  have tangent (i : Fin n) :
      (a i - b i) * (a i)⁻¹ ≤ Real.log (a i) - Real.log (b i) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hb i) (ha i))
    rw [Real.log_div (hb i).ne' (ha i).ne'] at h
    rw [ident]
    linarith
  constructor
  · have h := hw.trans (Finset.sum_le_sum (fun i _ => tangent i))
    rwa [Finset.sum_sub_distrib, sub_nonneg] at h
  · intro he
    funext i
    by_contra hi
    have h := Real.log_lt_sub_one_of_pos (div_pos (hb i) (ha i))
      (mt (div_eq_one_iff_eq (ha i).ne').mp (Ne.symm hi))
    rw [Real.log_div (hb i).ne' (ha i).ne'] at h
    have hlt : (a i - b i) * (a i)⁻¹ < Real.log (a i) - Real.log (b i) := by
      rw [ident]
      linarith
    have hs := hw.trans_lt (Finset.sum_lt_sum (fun j _ => tangent j)
      ⟨i, Finset.mem_univ _, hlt⟩)
    rw [Finset.sum_sub_distrib, he, sub_self] at hs
    exact lt_irrefl _ hs

/-- General-dimensional prefix-product inequality and its complete equality case. -/
theorem prefix_product_from_karamata
    (n : ℕ) (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hma : Monotone a) (hmb : Monotone b)
    (hp : ∀ k : Fin n, ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), b i ≤
      ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), a i)
    (ht : (∑ i, a i) = ∑ i, b i) :
    (∏ i, b i) ≤ (∏ i, a i) ∧ ((∏ i, a i) = (∏ i, b i) ↔ a = b) := by
  obtain ⟨hle, heq⟩ := strict_log_majorization n a b ha hb hma hmb hp ht
  have hpa : 0 < ∏ i, a i := Finset.prod_pos (fun i _ => ha i)
  have hpb : 0 < ∏ i, b i := Finset.prod_pos (fun i _ => hb i)
  have hla := Real.log_prod (s := Finset.univ) (fun i _ => (ha i).ne')
  have hlb := Real.log_prod (s := Finset.univ) (fun i _ => (hb i).ne')
  constructor
  · apply (Real.log_le_log_iff hpb hpa).mp
    rwa [hla, hlb]
  · constructor
    · intro h
      apply heq
      rw [← hla, ← hlb, h]
    · intro h; rw [h]

/-- Simplex volume reverses coefficient-product comparisons. -/
theorem cut_volume_from_product
    (d : ℕ) (a b : Fin d → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hp : (∏ i, b i) ≤ ∏ i, a i) :
    volume.real (cutRegion a) ≤ volume.real (cutRegion b) := by
  rw [simplex_volume d a ha, simplex_volume d b hb]
  apply one_div_le_one_div_of_le
  · exact mul_pos (by positivity) (Finset.prod_pos (fun i _ => hb i))
  · exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- Volume bound in arbitrary dimension from sorted prefixes. -/
theorem cut_volume_from_prefix
    (n : ℕ) (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hma : Monotone a) (hmb : Monotone b)
    (hp : ∀ k : Fin n, ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), b i ≤
      ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), a i)
    (ht : (∑ i, a i) = ∑ i, b i) :
    volume.real (cutRegion a) ≤ volume.real (cutRegion b) :=
  cut_volume_from_product n a b ha hb
    (prefix_product_from_karamata n a b ha hb hma hmb hp ht).1

/-- The sorting/prefix bridge now starts from minimal validity itself. -/
theorem minimal_valid_sorted_reduction (minimality : MinimalityInput)
    (rearrangement : BCDSZRearrangement)
    (q b : ℕ) (hp : q.Prime) (hq : 61 ≤ q) (hb : 0 < b) (hbq : b < q)
    (p : ℕ → ℝ) (hm : MinimalValidProfile q b p)
    (A : ℝ) (hA : ∀ i, 1 ≤ i → i < q → A ≤ p i) :
    ∃ f : ℕ → ℝ, FiniteMinimalProfile q (q-1) f ∧
      (∀ i j, i ≤ j → j < q → f i ≤ f j) ∧
      (∏ i : Fin (q-1), f (i.val+1)) = (∏ i : Fin (q-1), p (i.val+1)) ∧
      (∀ i, 1 ≤ i → i < q → A ≤ f i) ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 10 →
        A+((L : ℝ)*((L : ℝ)+1)/2-1)/((q-1 : ℕ) : ℝ) ≤
          f 1+prefixTotal f (L-1)) :=
  sorted_nine_prefix_reduction rearrangement q b hp hq hb hbq p
    ((minimality q b hp hb hbq p).mp hm) A hA

/-- Extreme-point bounds extend to the entire compact convex feasible set. -/
theorem bound_from_extreme_points
    (d : ℕ) (P : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℝ)
    (hn : P.Nonempty) (hc : IsCompact P) (hv : Convex ℝ P)
    (hcont : ContinuousOn F P) (hconv : ConvexOn ℝ P F)
    (C : ℝ) (hC : ∀ x ∈ extremePoints ℝ P, F x ≤ C) :
    ∀ y ∈ P, F y ≤ C := by
  obtain ⟨x,hx,hmax⟩ := bauer_maximum d P F hn hc hv hcont hconv
  intro y hy
  exact le_trans (hmax y hy) (hC x hx)

/-- Exact geometric ratio from the standard simplex formula. -/
theorem cut_volume_ratio
    (d : ℕ) (a b : Fin d → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    volume.real (cutRegion a)/volume.real (cutRegion b) =
      (∏ i, b i)/(∏ i, a i) := by
  rw [simplex_volume d a ha, simplex_volume d b hb]
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  have hpa : (∏ i, a i) ≠ 0 := ne_of_gt (Finset.prod_pos (fun i _ => ha i))
  have hpb : (∏ i, b i) ≠ 0 := ne_of_gt (Finset.prod_pos (fun i _ => hb i))
  field_simp

/-- Geometric two-ramp ratio once the actual coefficient products are identified.
Those identifications remain explicit hypotheses, not imported literature. -/
theorem two_ramp_volume_ratio
    (n r : ℕ) (hn : 0 < n) (a b : Fin (n+r) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hprodA : (∏ i, a i) = twoRampProduct n r)
    (hprodB : (∏ i, b i) = rampProduct (n+r) (n+r)) :
    volume.real (cutRegion a)/volume.real (cutRegion b) =
      ((n+r).factorial : ℝ)/((n : ℝ)+r)^(n+r) *
      ((n : ℝ)^n/n.factorial) * (((r : ℝ)+1)^r/r.factorial) := by
  rw [cut_volume_ratio (n+r) a b ha hb, hprodA, hprodB]
  exact multiplicative_product_ratio n r hn

/-- A grid lower bound, allowing an additional coefficient-approximation error. -/
theorem grid_separation_from_quadrature (literature : BVQuadratureInput)
    (f : ℝ → ℝ) (V : ℝ) (hV : 0 ≤ V) (hf : IntegrableOn f (Set.Icc 0 1))
    (hv : eVariationOn f (Set.Icc 0 1) ≤ ENNReal.ofReal V)
    (q : ℕ) (hq : 0 < q) (D I ε : ℝ)
    (hI : I ≤ ∫ x in Set.Icc (0 : ℝ) 1, f x)
    (hD : (∑ i ∈ Finset.range q, f ((i : ℝ)/q))/(q : ℝ)-ε ≤ D) :
    I-V/(q : ℝ)-ε ≤ D := by
  have h := (abs_le.mp (literature f V hV hf hv q hq)).1
  linarith

/-- Parseval in Hilbert-basis form is already proved in Mathlib. -/
theorem standard_parseval {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ι ℝ E) (x y : E) :
    ∑' i, inner ℝ x (b i)*inner ℝ (b i) y = inner ℝ x y :=
  b.tsum_inner_mul_inner x y

-- These are existing checked theorems, not additional literature assumptions.
#check MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
#check MeasureTheory.lintegral_prod
#check Stirling.factorial_isEquivalent_stirling

end JointCuts
