import Overlap
import Selection
open MeasureTheory
open scoped BigOperators ENNReal
namespace JointCuts

/-- Exact three-set lower-bound identity, with finite individual measures. -/
theorem triple_union_identity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B C : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (fA : μ A ≠ ∞) (fB : μ B ≠ ∞) (fC : μ C ≠ ∞) :
    μ.real ((A ∪ B) ∪ C) = μ.real (A ∪ B)+μ.real (A ∪ C)+μ.real (B ∪ C)
      -μ.real A-μ.real B-μ.real C+μ.real ((A ∩ B) ∩ C) := by
  have h1 := measureReal_union_add_inter (μ := μ) (s := A ∪ B) hC
  have h2 := measureReal_union_add_inter (μ := μ) (s := A) hC
  have h3 := measureReal_union_add_inter (μ := μ) (s := B) hC
  have h4 := measureReal_union_add_inter (μ := μ) (s := A ∩ C) (hB.inter hC)
  have hu : (A ∩ C) ∪ (B ∩ C) = (A ∪ B) ∩ C := by ext x; simp; tauto
  have hi : (A ∩ C) ∩ (B ∩ C) = (A ∩ B) ∩ C := by ext x; simp; tauto
  rw [hu, hi] at h4
  linarith

theorem triple_union_lower_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B C : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (fA : μ A ≠ ∞) (fB : μ B ≠ ∞) (fC : μ C ≠ ∞) :
    μ.real (A ∪ B)+μ.real (A ∪ C)+μ.real (B ∪ C)-μ.real A-μ.real B-μ.real C
      ≤ μ.real ((A ∪ B) ∪ C) := by
  rw [triple_union_identity μ A B C hA hB hC fA fB fC]
  have hn := measureReal_nonneg (μ := μ) (s := (A ∩ B) ∩ C)
  linarith

/-- Deleting any outside member leaves a pair. This applies to ordered triples
with repetitions, with no ranking assumption on the singleton volumes. -/
theorem triple_from_optimal_pair {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : ι → Set X) (g h t : ι) (M : ℝ)
    (hfin : ∀ i, μ (Q i) ≠ ∞)
    (hpair : ∀ i j, μ.real (Q i ∪ Q j) ≤ μ.real (Q g ∪ Q h))
    (hout : ∀ i, i ≠ g → i ≠ h → i ≠ t → μ.real (Q i) ≤ M)
    (hmargin : μ.real (Q g ∪ Q h) + M ≤ μ.real ((Q g ∪ Q h) ∪ Q t))
    (a b c : ι) :
    μ.real ((Q a ∪ Q b) ∪ Q c) ≤ μ.real ((Q g ∪ Q h) ∪ Q t) := by
  have drop (i j k : ι) (hk : μ.real (Q k) ≤ M) :
      μ.real ((Q i ∪ Q j) ∪ Q k) ≤ μ.real ((Q g ∪ Q h) ∪ Q t) :=
    (measureReal_union_le _ _).trans ((add_le_add (hpair i j) hk).trans hmargin)
  have inside (i : ι) (hi : ¬ μ.real (Q i) ≤ M) :
      Q i ⊆ (Q g ∪ Q h) ∪ Q t := by
    have : i = g ∨ i = h ∨ i = t := by
      by_contra! he
      exact hi (hout i he.1 he.2.1 he.2.2)
    rcases this with rfl | rfl | rfl <;> grind
  by_cases ha : μ.real (Q a) ≤ M
  · rw [show (Q a ∪ Q b) ∪ Q c = (Q b ∪ Q c) ∪ Q a by ac_rfl]
    exact drop b c a ha
  by_cases hb : μ.real (Q b) ≤ M
  · rw [show (Q a ∪ Q b) ∪ Q c = (Q a ∪ Q c) ∪ Q b by ac_rfl]
    exact drop a c b hb
  by_cases hc : μ.real (Q c) ≤ M
  · exact drop a b c hc
  exact measureReal_mono (Set.union_subset (Set.union_subset (inside a ha) (inside b hb))
    (inside c hc)) (measure_union_lt_top
      (measure_union_lt_top (hfin g).lt_top (hfin h).lt_top) (hfin t).lt_top).ne

/-- The unit simplex is contained in every cutoff whose coefficients are at most one. -/
theorem unit_simplex_subset_cut {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, a i ≤ 1) :
    {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ 1} ⊆ cutRegion a := by
  intro z hz
  refine ⟨hz.1, le_trans ?_ hz.2⟩
  exact Finset.sum_le_sum (fun i _ => by simpa using mul_le_mul_of_nonneg_right (ha i) (hz.1 i))

/-- Exact diagonal membership follows solely from the coefficient sum. -/
theorem diagonal_cut_iff {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ)
    (q t : ℝ) (hq : 0<q) (hsum : ∑ i, a i=q/2) :
    (fun _ => t) ∈ cutRegion a ↔ 0≤t ∧ t≤2/q := by
  simp only [cutRegion, Set.mem_setOf_eq, forall_const, ← Finset.sum_mul, hsum]
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht, (le_div_iff₀ hq).2 ?_⟩
    nlinarith
  · rintro ⟨ht,h⟩
    have hh := (le_div_iff₀ hq).mp h
    exact ⟨ht, by nlinarith⟩

/-- Symmetry on the full group fixes the total coefficient sum. -/
theorem minimal_symmetry_sum {G : Type*} [AddCommGroup G] [Fintype G]
    (p : G → ℝ) (b : G) (hsym : ∀ x, p x+p (b-x)=1) :
    ∑ x, p x = (Fintype.card G : ℝ)/2 := by
  have heq : (∑ x, p (b-x)) = ∑ x, p x := by
    exact Equiv.sum_comp (Equiv.subLeft b) p
  have hh : (∑ x, (p x+p (b-x))) = (Fintype.card G : ℝ) := by simp [hsym]
  simp only [Finset.sum_add_distrib, heq] at hh
  linarith

/-- Coefficient approximation gives a multiplicative comparison in both directions. -/
theorem coefficient_error_comparison (a b α ε : ℝ) (hα : 0<α)
    (ha : α≤a) (hb : α≤b) (hε : 0≤ε) (herr : |a-b|≤ε) :
    a ≤ (1+ε/α)*b ∧ b ≤ (1+ε/α)*a := by
  have he := abs_le.mp herr
  have h1 := mul_le_mul_of_nonneg_left hb (div_nonneg hε hα.le)
  have h2 := mul_le_mul_of_nonneg_left ha (div_nonneg hε hα.le)
  have hc : ε/α*α=ε := div_mul_cancel₀ ε (ne_of_gt hα)
  rw [hc] at h1 h2
  constructor <;> nlinarith

/-- A coefficient comparison gives the corresponding dilated-cut containment. -/
theorem cut_subset_dilation {ι : Type*} [Fintype ι] (a b : ι → ℝ) (c : ℝ)
    (hc : 0<c) (hab : ∀ i, b i ≤ c*a i) :
    cutRegion a ⊆ (fun z : ι → ℝ => c • z) '' cutRegion b := by
  intro z hz
  refine ⟨fun i => z i/c, ⟨fun i => div_nonneg (hz.1 i) hc.le, ?_⟩, ?_⟩
  · have hh : (∑ i, b i*z i) ≤ c*(∑ i, a i*z i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      nlinarith [mul_le_mul_of_nonneg_right (hab i) (hz.1 i)]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    apply (div_le_one hc).2
    nlinarith [hz.2]
  · funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp


/-- All cutoffs with a common coefficient sum have the same diagonal threshold. -/
theorem common_core_diagonal {κ ι : Type*} [Nonempty κ] [Fintype ι] [Nonempty ι]
    (a : κ → ι → ℝ) (q t : ℝ) (hq : 0<q) (hsum : ∀ j, ∑ i, a j i=q/2) :
    (fun _ => t) ∈ (⋂ j, cutRegion (a j)) ↔ 0≤t ∧ t≤2/q := by
  simp only [Set.mem_iInter, diagonal_cut_iff _ q t hq (hsum _), forall_const]

/-- The dual diagonal threshold for satisfying every cut. -/
theorem common_relaxation_diagonal {κ ι : Type*} [Nonempty κ] [Fintype ι]
    (a : κ → ι → ℝ) (q t : ℝ) (hq : 0<q) (hsum : ∀ j, ∑ i, a j i=q/2) :
    (∀ j, 1 ≤ ∑ i, a j i*t) ↔ 2/q≤t := by
  simp only [← Finset.sum_mul, hsum, forall_const]
  constructor
  · intro h; apply (div_le_iff₀ hq).2; nlinarith
  · intro h; have := (div_le_iff₀ hq).mp h; nlinarith

open scoped Pointwise
/-- Actual Lebesgue-volume distortion for unions under coefficient domination. -/
theorem volume_union_dilation_bound {κ : Type*} (d : ℕ) (A B : κ → Fin d → ℝ)
    (S : Finset κ) (c : ℝ) (hc : 0<c) (hAB : ∀ j ∈ S, ∀ i, B j i ≤ c*A j i) :
    volume (selectedUnion (fun j => cutRegion (A j)) S) ≤
      ENNReal.ofReal (c^d)*volume (selectedUnion (fun j => cutRegion (B j)) S) := by
  have hin : selectedUnion (fun j => cutRegion (A j)) S ⊆
      c • selectedUnion (fun j => cutRegion (B j)) S := by
    intro z hz
    obtain ⟨j,hjz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hj,hz⟩ := Set.mem_iUnion.mp hjz
    obtain ⟨y,hy,heq⟩ := cut_subset_dilation (A j) (B j) c hc (hAB j hj) hz
    change z ∈ (fun w : Fin d → ℝ => c • w) '' selectedUnion (fun j => cutRegion (B j)) S
    exact ⟨y, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj,hy⟩⟩, heq⟩
  have hv := measure_mono (μ := volume) hin
  rw [Measure.addHaar_smul_of_nonneg volume hc.le] at hv
  simpa using hv

/-- Both directions of the coefficient-error volume comparison, for each finite union. -/
theorem volume_union_error_comparison {κ : Type*} (d : ℕ) (A B : κ → Fin d → ℝ)
    (S : Finset κ) (α ε : ℝ) (hα : 0<α) (hε : 0≤ε)
    (hA : ∀ j ∈ S, ∀ i, α≤A j i) (hB : ∀ j ∈ S, ∀ i, α≤B j i)
    (herr : ∀ j ∈ S, ∀ i, |A j i-B j i|≤ε) :
    volume (selectedUnion (fun j => cutRegion (A j)) S) ≤ ENNReal.ofReal ((1+ε/α)^d)*
      volume (selectedUnion (fun j => cutRegion (B j)) S) ∧
    volume (selectedUnion (fun j => cutRegion (B j)) S) ≤ ENNReal.ofReal ((1+ε/α)^d)*
      volume (selectedUnion (fun j => cutRegion (A j)) S) := by
  have hc : 0<1+ε/α := by positivity
  constructor
  · apply volume_union_dilation_bound d A B S _ hc
    intro j hj i
    exact (coefficient_error_comparison _ _ α ε hα (hA j hj i) (hB j hj i) hε (herr j hj i)).2
  · apply volume_union_dilation_bound d B A S _ hc
    intro j hj i
    exact (coefficient_error_comparison _ _ α ε hα (hA j hj i) (hB j hj i) hε (herr j hj i)).1

/-- Taking suprema preserves a uniform multiplicative comparison, including infinite values. -/
theorem supremum_distortion {T : Type*} (V W : T → ℝ≥0∞) (L : ℝ≥0∞)
    (hVW : ∀ t, V t ≤ L*W t) (hWV : ∀ t, W t ≤ L*V t) :
    (⨆ t, V t) ≤ L*(⨆ t, W t) ∧ (⨆ t, W t) ≤ L*(⨆ t, V t) := by
  constructor
  · apply iSup_le; intro t
    exact (hVW t).trans (mul_le_mul le_rfl (le_iSup W t) zero_le zero_le)
  · apply iSup_le; intro t
    exact (hWV t).trans (mul_le_mul le_rfl (le_iSup V t) zero_le zero_le)


/-- Cutoff regions are measurable, independently of coefficient positivity. -/
theorem cutRegion_measurable (d : ℕ) (a : Fin d → ℝ) : MeasurableSet (cutRegion a) := by
  have hclosed : IsClosed (cutRegion a) := by
    change IsClosed ({z : Fin d → ℝ | ∀ i, 0≤z i} ∩ {z : Fin d → ℝ | ∑ i, a i*z i ≤ 1})
    apply IsClosed.inter
    · have h0 (i : Fin d) : IsClosed {z : Fin d → ℝ | 0≤z i} :=
        isClosed_le continuous_const (continuous_apply i)
      simpa only [Set.setOf_forall] using isClosed_iInter h0
    · apply isClosed_le _ continuous_const
      fun_prop
  exact hclosed.measurableSet

/-- A positive lower coefficient bound puts each cutoff inside a compact box. -/
theorem cutRegion_finite (d : ℕ) (a : Fin d → ℝ) (α : ℝ)
    (hα : 0<α) (ha : ∀ i, α≤a i) : volume (cutRegion a) ≠ ∞ := by
  have hin : cutRegion a ⊆ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1/α) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    intro i
    have hterm : a i*z i ≤ ∑ j, a j*z j := Finset.single_le_sum
      (fun j _ => mul_nonneg (le_trans hα.le (ha j)) (hz.1 j)) (Finset.mem_univ i)
    have hmul := mul_le_mul_of_nonneg_right (ha i) (hz.1 i)
    apply (le_div_iff₀ hα).2
    nlinarith [hz.2]
  exact measure_ne_top_of_subset hin isCompact_Icc.measure_ne_top

#print axioms cutRegion_measurable
#print axioms cutRegion_finite
#print axioms volume_union_error_comparison
#print axioms supremum_distortion
#print axioms triple_union_lower_bound
#print axioms diagonal_cut_iff
#print axioms minimal_symmetry_sum
#print axioms coefficient_error_comparison
#print axioms cut_subset_dilation
end JointCuts
