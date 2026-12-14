import Tent

open Set Function
namespace JointCuts

/-- An affine identity on all extreme points of a compact set extends to the set.
Here the affine identity fixes the sum of a tuple. -/
theorem compact_sum_identity {k d : ℕ} {S : Set (Fin k → Fin d → ℝ)}
    (hs : IsCompact S) (c : Fin d → ℝ)
    (he : ∀ A ∈ extremePoints ℝ S, ∑ i, A i = c) :
    ∀ B ∈ S, ∑ i, B i = c := by
  intro B hb
  let f := fun A : Fin k → Fin d → ℝ => ‖(∑ i, A i) - c‖
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨u,hu,hm⟩ := hs.exists_isMaxOn ⟨B,hb⟩ hc.continuousOn
  let T := S ∩ f ⁻¹' {f u}
  have ht : IsCompact T := hs.inter_right (isClosed_singleton.preimage hc)
  have hst : IsExtreme ℝ S T := by
    refine ⟨inter_subset_left, ?_⟩
    rintro x hx y hy z hz ⟨a,b,ha,hb',hab,rfl⟩
    refine ⟨hx, show f x = f u from (hm hx).antisymm ?_⟩
    have eq : (∑ i, (a • x + b • y) i) - c =
        a • ((∑ i, x i) - c) + b • ((∑ i, y i) - c) := by
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, smul_sub]
      have h : a • c + b • c = c := by rw [← add_smul,hab,one_smul]
      rw [sub_add_sub_comm, h]
    have bound : f u ≤ a*f x + b*f y := by
      rw [← (show f (a • x + b • y) = f u from hz.2)]
      unfold f
      rw [eq]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha.le, norm_smul_of_nonneg hb'.le])
    apply le_of_mul_le_mul_left _ ha
    nlinarith [mul_le_mul_of_nonneg_left (hm hy) hb'.le,
      congrArg (fun t : ℝ => t * f u) hab]
  obtain ⟨A,hA⟩ := ht.extremePoints_nonempty ⟨u,hu,rfl⟩
  have hzero : f A = 0 := by unfold f; rw [he A (hst.extremePoints_subset_extremePoints hA),sub_self,norm_zero]
  have hle := (hm hb).trans_eq (show f A = f u from hA.1.2).symm
  exact sub_eq_zero.mp (norm_eq_zero.mp ((hle.trans_eq hzero).antisymm (norm_nonneg _)))

/-- If all maximizing extreme tuples have the same sum, every maximizing
tuple is extreme. Neither convexity of P nor a finite vertex list is required. -/
theorem union_sum_rigidity {k d : ℕ} [NeZero k] (P : Set (Fin d → ℝ))
    (hc : IsCompact P) (hp : ∀ x ∈ P, ∀ j, 0 < x j)
    (A : Fin k → Fin d → ℝ) (hA : ∀ i, A i ∈ P)
    (hm : ∀ B : Fin k → Fin d → ℝ, (∀ i, B i ∈ P) → unionScore B ≤ unionScore A)
    (c : Fin d → ℝ)
    (hsum : ∀ B : Fin k → Fin d → ℝ, (∀ i, B i ∈ extremePoints ℝ P) →
      unionScore B = unionScore A → ∑ i, B i = c) :
    ∀ i, A i ∈ extremePoints ℝ P := by
  let D := Set.univ.pi (fun _ : Fin k => P)
  have hD : IsCompact D := isCompact_univ_pi (fun _ => hc)
  have hpos : D ⊆ positiveTuples k d := fun x hx i => hp _ (hx i (mem_univ _))
  have hcont := (unionScore_continuous k d).mono hpos
  let S := D ∩ unionScore ⁻¹' {unionScore A}
  have hs : IsCompact S := hD.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hD.isClosed isClosed_singleton) inter_subset_left
  have hmax (B) (hB : B ∈ D) := hm B (fun i => hB i (mem_univ _))
  have he : IsExtreme ℝ D S := by
    refine ⟨inter_subset_left, ?_⟩
    rintro x hx y hy z hz ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨hx, show unionScore x = unionScore A from (hmax x hx).antisymm ?_⟩
    have hz' : unionScore (a • x + b • y) = unionScore A := hz.2
    have h := (unionScore_convex k d).2 (hpos hx) (hpos hy) ha.le hb.le hab
    rw [hz', smul_eq_mul, smul_eq_mul] at h
    apply le_of_mul_le_mul_left _ ha
    nlinarith [mul_le_mul_of_nonneg_left (hmax y hy) hb.le,
      congrArg (fun t : ℝ => t * unionScore A) hab]
  have hall : ∀ B ∈ S, ∑ i, B i = c := by
    apply compact_sum_identity hs
    intro B hB
    have h := he.extremePoints_subset_extremePoints hB
    unfold D at h
    rw [extremePoints_pi] at h
    exact hsum B (fun i => h i (mem_univ _)) hB.1.2
  have hAS : A ∈ S := ⟨fun i _ => hA i,rfl⟩
  intro i
  refine ⟨hA i, ?_⟩
  intro x hx y hy hseg
  have upd (w) (hw : w ∈ P) : update A i w ∈ D := by
    intro j _
    by_cases h : j = i
    · subst j; rwa [update_self]
    · rw [update_of_ne h]; exact hA j
  have hX : update A i x ∈ S := by
    apply he.2 (upd x hx) (upd y hy) hAS
    rw [← Pi.image_update_openSegment]
    exact ⟨_,hseg,update_eq_self _ _⟩
  have h := (hall _ hX).trans (hall (update A i (A i)) (by rwa [update_eq_self])).symm
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sum_update_of_mem (Finset.mem_univ i)] at h
  exact add_right_cancel h

end JointCuts
