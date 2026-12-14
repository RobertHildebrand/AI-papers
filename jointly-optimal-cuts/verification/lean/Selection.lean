import Mathlib
open scoped BigOperators ENNReal
open MeasureTheory
namespace JointCuts

/-- The measurable union associated with a finite candidate family. -/
def selectedUnion {ι X : Type*} (Q : ι → Set X) (S : Finset ι) : Set X := ⋃ i ∈ S, Q i

theorem selectedUnion_mono {ι X : Type*} (Q : ι → Set X) {A B : Finset ι} (h : A ⊆ B) :
    selectedUnion Q A ⊆ selectedUnion Q B := by
  intro x hx
  simp only [selectedUnion, Set.mem_iUnion] at *
  obtain ⟨i,hi,hx⟩ := hx
  exact ⟨i,h hi,hx⟩

theorem diminishing_marginal {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : ι → Set X) {A B : Finset ι} (h : A ⊆ B) (i : ι) :
    μ (Q i \ selectedUnion Q B) ≤ μ (Q i \ selectedUnion Q A) := by
  apply measure_mono
  exact Set.sdiff_subset_sdiff_right (selectedUnion_mono Q h)

theorem union_submodular {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) (Q : ι → Set X) (hQ : ∀ i, MeasurableSet (Q i)) (A B : Finset ι) :
    μ (selectedUnion Q (A ∪ B))+μ (selectedUnion Q (A ∩ B)) ≤
      μ (selectedUnion Q A)+μ (selectedUnion Q B) := by
  have hu : selectedUnion Q (A ∪ B) = selectedUnion Q A ∪ selectedUnion Q B := by
    ext x; simp [selectedUnion, or_and_right, exists_or]
  have hi : selectedUnion Q (A ∩ B) ⊆ selectedUnion Q A ∩ selectedUnion Q B := by
    intro x hx
    exact ⟨selectedUnion_mono Q Finset.inter_subset_left hx,
      selectedUnion_mono Q Finset.inter_subset_right hx⟩
  have hm : MeasurableSet (selectedUnion Q B) := by
    exact B.measurableSet_biUnion (fun i _ => hQ i)
  rw [hu]
  calc
    _ ≤ μ (selectedUnion Q A ∪ selectedUnion Q B)+μ (selectedUnion Q A ∩ selectedUnion Q B) :=
      add_le_add le_rfl (measure_mono hi)
    _ = _ := measure_union_add_inter _ hm

/-- The geometric upper bound behind the posterior marginal certificate. -/
theorem marginal_union_bound {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : ι → Set X) (A B : Finset ι) :
    μ (selectedUnion Q B) ≤ μ (selectedUnion Q A)+∑ i ∈ B, μ (Q i \ selectedUnion Q A) := by
  have hin : selectedUnion Q B ⊆ selectedUnion Q A ∪
      ⋃ i ∈ B, (Q i \ selectedUnion Q A) := by
    intro x hx
    by_cases ha : x ∈ selectedUnion Q A
    · exact Or.inl ha
    · right
      simp only [selectedUnion, Set.mem_iUnion] at hx
      obtain ⟨i,hi,hx⟩ := hx
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hx, ha⟩⟩
  exact (measure_mono hin).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_biUnion_finset_le B _)))

theorem marginal_uniform_bound {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : ι → Set X) (A B : Finset ι) (R : ℝ≥0∞)
    (hR : ∀ i ∈ B, μ (Q i \ selectedUnion Q A) ≤ R) :
    μ (selectedUnion Q B) ≤ μ (selectedUnion Q A)+(B.card : ℝ≥0∞)*R := by
  refine (marginal_union_bound μ Q A B).trans (add_le_add le_rfl ?_)
  simpa using Finset.sum_le_sum hR

/-- The scalar recurrence in the classical greedy guarantee. -/
theorem greedy_gap_bound (gap : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hstep : ∀ n, gap (n+1) ≤ r*gap n) (n : ℕ) : gap n ≤ r^n*gap 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      gap (n+1) ≤ r*gap n := hstep n
      _ ≤ r*(r^n*gap 0) := mul_le_mul_of_nonneg_left ih hr
      _ = r^(n+1)*gap 0 := by ring

/-- Pair certificate backend: only symmetry, diagonal values, and subadditivity of union scores. -/
theorem pair_selection_certificate {ι : Type*} (E : Set ι) (g h : ι)
    (V : ι → ℝ) (U : ι → ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hmax : ∀ a ∈ E, V a ≤ V g)
    (hout : ∀ a ∈ E, a ≠ g → a ≠ h → V a ≤ M)
    (hdiag : ∀ a, U a a = V a) (hsym : ∀ a b, U a b = U b a)
    (hsub : ∀ a b, U a b ≤ V a+V b) (hcert : V g+M ≤ U g h) :
    ∀ a ∈ E, ∀ b ∈ E, U a b ≤ U g h := by
  intro a ha b hb
  by_cases hab : a=b
  · subst b; rw [hdiag]; linarith [hmax a ha]
  by_cases hag : a=g
  · subst a
    by_cases hbh : b=h
    · subst b; rfl
    · have h := hout b hb (Ne.symm hab) hbh
      linarith [hsub g b]
  by_cases hah : a=h
  · subst a
    by_cases hbg : b=g
    · subst b; rw [hsym]
    · have houtb := hout b hb hbg (Ne.symm hab)
      linarith [hsub h b, hmax h ha]
  · have h := hout a ha hag hah
    linarith [hsub a b, hmax b hb]


/-- The triple certificate's ranked-competitor argument. Rank 0,1,2 denotes the
three selected cuts. Sorting and extension of smaller subsets are separate interfaces. -/
theorem ranked_triple_certificate (V : ℕ → ℝ) (U : ℕ → ℕ → ℕ → ℝ)
    (P M : ℝ) (hmono : Antitone V) (hout : ∀ n, 3 ≤ n → V n ≤ M)
    (hsub : ∀ a b c, U a b c ≤ V a+V b+V c)
    (hpair : ∀ c, U 0 1 c ≤ P+V c)
    (a b c : ℕ) (hab : a<b) (hbc : b<c) (hnot : ¬(a=0 ∧ b=1 ∧ c=2)) :
    U a b c ≤ max (P+M) (V 0+V 2+M) := by
  by_cases ha : a=0
  · subst a
    by_cases hb : b=1
    · subst b
      have hc : 3 ≤ c := by omega
      exact (le_trans (hpair c) (add_le_add le_rfl (hout c hc))).trans (le_max_left _ _)
    · have hb2 : 2 ≤ b := by omega
      have hc3 : 3 ≤ c := by omega
      have hbound : U 0 b c ≤ V 0+V 2+M := by
        linarith [hsub 0 b c, hmono hb2, hout c hc3]
      exact hbound.trans (le_max_right _ _)
  · have hb2 : 2 ≤ b := by omega
    have hc3 : 3 ≤ c := by omega
    have hbound : U a b c ≤ V 0+V 2+M := by
      linarith [hsub a b c, hmono (Nat.zero_le a), hmono hb2, hout c hc3]
    exact hbound.trans (le_max_right _ _)

/-- The scalar approximation consequence of the marginal certificate. -/
theorem marginal_approximation (F O R K ε : ℝ) (hK : 0<K) (he : 0≤ε)
    (hbound : O ≤ F+K*R) (hR : R ≤ ε*F/K) : O/(1+ε) ≤ F := by
  apply (div_le_iff₀ (by positivity : 0<1+ε)).2
  have h := (le_div_iff₀ hK).mp hR
  nlinarith


/-- The exact finite-budget greedy factor, once the marginal-gap step is established. -/
theorem greedy_factor_from_step (F : ℕ → ℝ) (O : ℝ) (k : ℕ) (hk : 0<k)
    (hzero : F 0=0)
    (hstep : ∀ n, O-F (n+1) ≤ (1-1/(k : ℝ))*(O-F n)) :
    (1-(1-1/(k : ℝ))^k)*O ≤ F k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 ≤ 1-1/(k : ℝ) := by
    have := (div_le_one (by positivity : (0 : ℝ)<k)).2 hk1
    linarith
  have h := greedy_gap_bound (fun n => O-F n) (1-1/(k : ℝ)) hr hstep k
  simp only [hzero, sub_zero] at h
  nlinarith

#print axioms greedy_factor_from_step
#print axioms ranked_triple_certificate
#print axioms marginal_approximation
#print axioms union_submodular
#print axioms marginal_uniform_bound
#print axioms greedy_gap_bound
#print axioms pair_selection_certificate
end JointCuts
