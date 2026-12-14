import Greedy
import FiniteGeometry
open MeasureTheory
open scoped BigOperators ENNReal
namespace JointCuts

/-- The triple lower bound specialized to actual positive-coefficient cutoff regions. -/
theorem cut_triple_lower_bound (d : ℕ) (a b c : Fin d → ℝ) (α : ℝ) (hα : 0<α)
    (ha : ∀ i, α≤a i) (hb : ∀ i, α≤b i) (hc : ∀ i, α≤c i) :
    volume.real (cutRegion a ∪ cutRegion b)+volume.real (cutRegion a ∪ cutRegion c)+
      volume.real (cutRegion b ∪ cutRegion c)-volume.real (cutRegion a)-
      volume.real (cutRegion b)-volume.real (cutRegion c) ≤
      volume.real ((cutRegion a ∪ cutRegion b) ∪ cutRegion c) :=
  triple_union_lower_bound volume _ _ _ (cutRegion_measurable d a) (cutRegion_measurable d b)
    (cutRegion_measurable d c) (cutRegion_finite d a α hα ha)
    (cutRegion_finite d b α hα hb) (cutRegion_finite d c α hα hc)

/-- The classical greedy bound specialized to the paper's cutoff-volume objective. -/
theorem greedy_cut_volume_bound {ι : Type*} [DecidableEq ι] (d : ℕ)
    (Q : ι → Fin d → ℝ) (α : ℝ) (hα : 0<α) (hQ : ∀ j i, α≤Q j i)
    (E B : Finset ι) (hBE : B ⊆ E) (k : ℕ) (hk : 0<k) (hcard : B.card≤k)
    (S : ℕ → Finset ι) (choose : ℕ → ι) (hS0 : S 0=∅)
    (hchoose : ∀ n, choose n ∈ E) (hnext : ∀ n, S (n+1)=insert (choose n) (S n))
    (hbest : ∀ n i, i ∈ E → volume.real (selectedUnion (fun j => cutRegion (Q j)) (insert i (S n))) ≤
      volume.real (selectedUnion (fun j => cutRegion (Q j)) (insert (choose n) (S n)))) :
    (1-Real.exp (-1))*volume.real (selectedUnion (fun j => cutRegion (Q j)) B) ≤
      volume.real (selectedUnion (fun j => cutRegion (Q j)) (S k)) :=
  greedy_coverage_exponential volume (fun j => cutRegion (Q j))
    (fun j => cutRegion_measurable d (Q j)) (fun j => cutRegion_finite d (Q j) α hα (hQ j))
    E B hBE k hk hcard S choose hS0 hchoose hnext hbest

/-- Real-valued volume distortion; positive lower bounds discharge all finiteness conditions. -/
theorem real_volume_error_comparison {κ : Type*} (d : ℕ) (A B : κ → Fin d → ℝ)
    (S : Finset κ) (α ε : ℝ) (hα : 0<α) (hε : 0≤ε)
    (hA : ∀ j i, α≤A j i) (hB : ∀ j i, α≤B j i)
    (herr : ∀ j ∈ S, ∀ i, |A j i-B j i|≤ε) :
    volume.real (selectedUnion (fun j => cutRegion (A j)) S) ≤ ((1+ε/α)^d)*
      volume.real (selectedUnion (fun j => cutRegion (B j)) S) ∧
    volume.real (selectedUnion (fun j => cutRegion (B j)) S) ≤ ((1+ε/α)^d)*
      volume.real (selectedUnion (fun j => cutRegion (A j)) S) := by
  have hh := volume_union_error_comparison d A B S α ε hα hε (fun j _ => hA j) (fun j _ => hB j) herr
  have hfA := selectedUnion_finite volume (fun j => cutRegion (A j))
    (fun j => cutRegion_finite d (A j) α hα (hA j)) S
  have hfB := selectedUnion_finite volume (fun j => cutRegion (B j))
    (fun j => cutRegion_finite d (B j) α hα (hB j)) S
  have hnon : 0 ≤ (1+ε/α)^d := by positivity
  constructor
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfB) hh.1
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnon] using h
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfA) hh.2
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnon] using h

/-- The corresponding real supremum comparison, with boundedness explicit. -/
theorem real_supremum_distortion {T : Type*} [Nonempty T] (V W : T → ℝ) (L : ℝ)
    (hL : 0≤L) (hV : BddAbove (Set.range V)) (hW : BddAbove (Set.range W))
    (hVW : ∀ t, V t ≤ L*W t) (hWV : ∀ t, W t ≤ L*V t) :
    sSup (Set.range V) ≤ L*sSup (Set.range W) ∧
    sSup (Set.range W) ≤ L*sSup (Set.range V) := by
  constructor
  · apply csSup_le (Set.range_nonempty V)
    rintro _ ⟨t,rfl⟩
    exact (hVW t).trans (mul_le_mul_of_nonneg_left (le_csSup hW (Set.mem_range_self t)) hL)
  · apply csSup_le (Set.range_nonempty W)
    rintro _ ⟨t,rfl⟩
    exact (hWV t).trans (mul_le_mul_of_nonneg_left (le_csSup hV (Set.mem_range_self t)) hL)

#print axioms cut_triple_lower_bound
#print axioms greedy_cut_volume_bound
#print axioms real_volume_error_comparison
#print axioms real_supremum_distortion
end JointCuts
