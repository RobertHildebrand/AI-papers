import Selection
open scoped BigOperators
namespace JointCuts

/-- Submodularity bounds the gain of a whole competing family by initial marginals. -/
theorem union_gain_le_sum {ι : Type*} [DecidableEq ι] (F : Finset ι → ℝ)
    (hd : ∀ A B, A ⊆ B → ∀ i, F (insert i B)-F B ≤ F (insert i A)-F A)
    (A B : Finset ι) : F (A ∪ B) ≤ F A+∑ i ∈ B, (F (insert i A)-F A) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    have hh := hd A (A ∪ B) Finset.subset_union_left i
    rw [Finset.sum_insert hi]
    rw [Finset.union_insert]
    linarith

/-- Exact greedy selection, allowing repeated choices once the family is exhausted. -/
theorem greedy_selection_factor {ι : Type*} [DecidableEq ι] (F : Finset ι → ℝ)
    (hzero : F ∅=0) (hmono : Monotone F)
    (hd : ∀ A B, A ⊆ B → ∀ i, F (insert i B)-F B ≤ F (insert i A)-F A)
    (E B : Finset ι) (hBE : B ⊆ E) (k : ℕ) (hk : 0<k) (hcard : B.card ≤ k)
    (S : ℕ → Finset ι) (choose : ℕ → ι) (hS0 : S 0=∅)
    (hnext : ∀ n, S (n+1)=insert (choose n) (S n))
    (hbest : ∀ n i, i ∈ E → F (insert i (S n))-F (S n) ≤ F (S (n+1))-F (S n)) :
    (1-(1-1/(k : ℝ))^k)*F B ≤ F (S k) := by
  apply greedy_factor_from_step (fun n => F (S n)) (F B) k hk
  · rw [hS0, hzero]
  · intro n
    have hgain : 0 ≤ F (S (n+1))-F (S n) := by
      rw [hnext]
      exact sub_nonneg.mpr (hmono (Finset.subset_insert _ _))
    have hgap := (hmono (Finset.subset_union_right : B ⊆ S n ∪ B)).trans
      (union_gain_le_sum F hd (S n) B)
    have hsum : (∑ i ∈ B, (F (insert i (S n))-F (S n))) ≤
        (B.card : ℝ)*(F (S (n+1))-F (S n)) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun i hi => hbest n i (hBE hi))
    have hmul : (B.card : ℝ)*(F (S (n+1))-F (S n)) ≤
        (k : ℝ)*(F (S (n+1))-F (S n)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hgain
    have hkpos : (0 : ℝ)<k := by exact_mod_cast hk
    have hdiv : (F B-F (S n))/(k : ℝ) ≤ F (S (n+1))-F (S n) :=
      (div_le_iff₀ hkpos).2 (by linarith)
    simp only [div_eq_mul_inv] at hdiv ⊢
    nlinarith

/-- The classical exponential comparison for the finite greedy factor. -/
theorem greedy_factor_ge_one_sub_inv_e (k : ℕ) (hk : 0<k) :
    1-Real.exp (-1) ≤ 1-(1-1/(k : ℝ))^k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ)<k := by positivity
  have hr : 0 ≤ 1-1/(k : ℝ) := by
    have := (div_le_one hkpos).2 hk1
    linarith
  have he : 1-1/(k : ℝ) ≤ Real.exp (-(1/(k : ℝ))) := by
    have := Real.add_one_le_exp (-(1/(k : ℝ)))
    linarith
  have hp := pow_le_pow_left₀ hr he k
  rw [← Real.exp_nat_mul] at hp
  have heq : (k : ℝ)*(-(1/(k : ℝ))) = -1 := by field_simp
  rw [heq] at hp
  linarith


open MeasureTheory
open scoped ENNReal

/-- Finite unions of finite-measure candidate regions have finite measure. -/
theorem selectedUnion_finite {ι X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : ι → Set X) (hfin : ∀ i, μ (Q i) ≠ ∞) (S : Finset ι) :
    μ (selectedUnion Q S) ≠ ∞ := by
  apply ne_of_lt
  exact (measure_biUnion_finset_le S Q).trans_lt (ENNReal.sum_lt_top.mpr (fun i hi => (hfin i).lt_top))

/-- Real-valued marginal gain equals the measure of the additional region. -/
theorem real_marginal_identity {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) (Q : ι → Set X) (hQ : ∀ i, MeasurableSet (Q i))
    (hfin : ∀ i, μ (Q i) ≠ ∞) (S : Finset ι) (i : ι) :
    μ.real (selectedUnion Q (insert i S))-μ.real (selectedUnion Q S) =
      μ.real (Q i \ selectedUnion Q S) := by
  have hS : MeasurableSet (selectedUnion Q S) := S.measurableSet_biUnion (fun j _ => hQ j)
  have hu : selectedUnion Q (insert i S) = Q i ∪ selectedUnion Q S := by
    ext x; simp [selectedUnion]
  have h1 := measureReal_union_add_inter (μ := μ) (s := Q i) hS (hfin i) (selectedUnion_finite μ Q hfin S)
  have h2 := measureReal_sdiff_add_inter (μ := μ) (s := Q i) hS (hfin i)
  rw [hu]
  linarith

/-- Full finite-budget greedy coverage bound for measurable finite-measure sets. -/
theorem greedy_coverage_bound {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) (Q : ι → Set X) (hQ : ∀ i, MeasurableSet (Q i))
    (hfin : ∀ i, μ (Q i) ≠ ∞) (E B : Finset ι) (hBE : B ⊆ E)
    (k : ℕ) (hk : 0<k) (hcard : B.card ≤ k)
    (S : ℕ → Finset ι) (choose : ℕ → ι) (hS0 : S 0=∅)
    (hchoose : ∀ n, choose n ∈ E)
    (hnext : ∀ n, S (n+1)=insert (choose n) (S n))
    (hbest : ∀ n i, i ∈ E → μ.real (selectedUnion Q (insert i (S n))) ≤
      μ.real (selectedUnion Q (insert (choose n) (S n)))) :
    (1-(1-1/(k : ℝ))^k)*μ.real (selectedUnion Q B) ≤ μ.real (selectedUnion Q (S k)) := by
  refine greedy_selection_factor (fun A => μ.real (selectedUnion Q A))
    (by simp [selectedUnion]) ?_ ?_ E B hBE k hk hcard S choose hS0 hnext ?_
  · intro A B hAB
    exact measureReal_mono (selectedUnion_mono Q hAB) (selectedUnion_finite μ Q hfin B)
  · intro A B hAB i
    rw [real_marginal_identity μ Q hQ hfin B i, real_marginal_identity μ Q hQ hfin A i]
    exact measureReal_mono (Set.sdiff_subset_sdiff_right (selectedUnion_mono Q hAB))
      (measure_ne_top_of_subset Set.sdiff_subset (hfin i))
  · intro n i hi
    rw [hnext]
    exact sub_le_sub_right (hbest n i hi) _

/-- The usual 1-1/e guarantee, now for actual measure coverage. -/
theorem greedy_coverage_exponential {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) (Q : ι → Set X) (hQ : ∀ i, MeasurableSet (Q i))
    (hfin : ∀ i, μ (Q i) ≠ ∞) (E B : Finset ι) (hBE : B ⊆ E)
    (k : ℕ) (hk : 0<k) (hcard : B.card ≤ k)
    (S : ℕ → Finset ι) (choose : ℕ → ι) (hS0 : S 0=∅)
    (hchoose : ∀ n, choose n ∈ E)
    (hnext : ∀ n, S (n+1)=insert (choose n) (S n))
    (hbest : ∀ n i, i ∈ E → μ.real (selectedUnion Q (insert i (S n))) ≤
      μ.real (selectedUnion Q (insert (choose n) (S n)))) :
    (1-Real.exp (-1))*μ.real (selectedUnion Q B) ≤ μ.real (selectedUnion Q (S k)) := by
  exact (mul_le_mul_of_nonneg_right (greedy_factor_ge_one_sub_inv_e k hk) measureReal_nonneg).trans
    (greedy_coverage_bound μ Q hQ hfin E B hBE k hk hcard S choose hS0 hchoose hnext hbest)


/-- The greedy trace stays in the candidate family and respects its cut budget. -/
theorem greedy_trace_admissible {ι : Type*} [DecidableEq ι] (E : Finset ι)
    (S : ℕ → Finset ι) (choose : ℕ → ι) (hS0 : S 0=∅)
    (hchoose : ∀ n, choose n ∈ E)
    (hnext : ∀ n, S (n+1)=insert (choose n) (S n)) (n : ℕ) :
    S n ⊆ E ∧ (S n).card ≤ n := by
  induction n with
  | zero => simp [hS0]
  | succ n ih =>
    rw [hnext]
    exact ⟨Finset.insert_subset (hchoose n) ih.1,
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih.2 1)⟩

#print axioms greedy_trace_admissible
#print axioms greedy_coverage_exponential
#print axioms greedy_selection_factor
#print axioms greedy_factor_ge_one_sub_inv_e
end JointCuts
