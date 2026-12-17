import GeometricPack
open MeasureTheory Delta Set Matrix
open scoped Pointwise Topology
noncomputable section
namespace Radial
variable {n m : ℕ} (a : Fin m → V n)

def signed := convexHull ℝ (insert (0 : V n) (range a ∪ range fun i => -a i))

lemma signed_cv : Convex ℝ (signed a) := convex_convexHull ℝ _
lemma signed_compact : IsCompact (signed a) :=
  (((finite_range a).union (finite_range fun i => -a i)).insert 0).isCompact_convexHull ℝ
lemma row_mem (i : Fin m) : a i ∈ signed a :=
  subset_convexHull ℝ _ (Or.inr (Or.inl ⟨i,rfl⟩))
lemma row_neg (i : Fin m) : -a i ∈ signed a :=
  subset_convexHull ℝ _ (Or.inr (Or.inr ⟨i,rfl⟩))
lemma signed_zero : 0 ∈ signed a := subset_convexHull ℝ _ (Or.inl rfl)

theorem signed_symm : ∀ d ∈ signed a, -d ∈ signed a := by
  suffices signed a ⊆ {d | -d ∈ signed a} from fun _ hd => this hd
  apply convexHull_min
  · rintro _ (rfl|⟨i,rfl⟩|⟨i,rfl⟩)
    · simpa using signed_zero a
    · exact row_neg a i
    · simpa using row_mem a i
  intro x hx y hy r s hr hs hrs
  change -(r • x + s • y) ∈ signed a
  rw [neg_add,← smul_neg,← smul_neg]
  exact signed_cv a hx hy hr hs hrs

def strictDual (S : Set (V n)) := {v | ∀ d ∈ S, |d ⬝ᵥ v| < 1}

theorem signed_dual : strictDual (signed a) = {v | ∀ i, |a i ⬝ᵥ v| < 1} := by
  ext v
  constructor
  · exact fun h i => h _ (row_mem a i)
  intro hv
  suffices signed a ⊆ {l | |l ⬝ᵥ v| < 1} from fun _ hl => this hl
  apply convexHull_min
  · rintro _ (rfl|⟨i,rfl⟩|⟨i,rfl⟩)
    · simp
    · exact hv i
    · simpa using hv i
  intro x hx y hy r s hr hs hrs
  change |(r • x + s • y) ⬝ᵥ v| < 1
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  exact combine hx hy hr hs hrs

theorem signed_nhds (rank : ∃ f, (rows a f).det ≠ 0) : signed a ∈ 𝓝 0 := by
  obtain ⟨f,hf⟩ := rank
  by_cases hn : n = 0
  · subst n
    exact Filter.Eventually.of_forall fun x => (Subsingleton.elim (0 : V 0) x) ▸ signed_zero a
  have hp : 0 < (n : ℝ) := by positivity
  let B := rows a f
  let w := fun x : V n => x ᵥ* B⁻¹
  have near : ∀ᶠ x in 𝓝 (0 : V n), ∀ i, |(n:ℝ)*w x i| < 1 := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous fun x : V n => |(n:ℝ)*w x i| :=
      (continuous_const.mul (continuous_id.dotProduct (continuous_const (y := fun j => B⁻¹ j i)))).abs
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp [w]))
  apply near.mono
  intro x hx
  have eq : ∑ i, (n:ℝ)⁻¹ • (((n:ℝ)*w x i) • a (f i)) = x := by
    simp_rw [smul_smul,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
    change ∑ i, w x i • B i = x
    rw [← vecMul_eq_sum]
    unfold w
    rw [vecMul_vecMul,nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hf),vecMul_one]
  refine eq ▸ (signed_cv a).sum_mem (fun _ _ => by positivity)
    (by simp [hp.ne']) ?_
  intro i _
  rcases le_total 0 ((n:ℝ)*w x i) with h|h
  · exact (signed_cv a).smul_mem_of_zero_mem (signed_zero a) (row_mem a (f i))
      ⟨h,(abs_lt.mp (hx i)).2.le⟩
  rw [← neg_smul_neg]
  exact (signed_cv a).smul_mem_of_zero_mem (signed_zero a) (row_neg a (f i))
    ⟨neg_nonneg.mpr h,by linarith [(abs_lt.mp (hx i)).1]⟩

#print axioms signed_nhds
#print axioms signed_dual
#print axioms signed_symm
end Radial
