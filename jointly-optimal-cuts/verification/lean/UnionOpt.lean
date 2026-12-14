import Tent
import VertexTransfer

open Set Function
namespace JointCuts

/-- A compact positive coefficient family suffices, even without convexity. -/
theorem extreme_union_optimum (k d : ℕ) [NeZero k] (P : Set (Fin d → ℝ))
    (hn : P.Nonempty) (hc : IsCompact P)
    (hp : ∀ x ∈ P, ∀ j, 0 < x j) :
    ∃ A : Fin k → Fin d → ℝ, (∀ i, A i ∈ extremePoints ℝ P) ∧
      ∀ B : Fin k → Fin d → ℝ, (∀ i, B i ∈ P) → unionScore B ≤ unionScore A := by
  let D := Set.univ.pi (fun _ : Fin k => P)
  have hD : IsCompact D := isCompact_univ_pi (fun _ => hc)
  have hpos : D ⊆ positiveTuples k d := fun x hx i => hp _ (hx i (mem_univ _))
  have hcont := (unionScore_continuous k d).mono hpos
  obtain ⟨p,hp'⟩ := hn
  obtain ⟨u,hu,hm⟩ := hD.exists_isMaxOn ⟨fun _ => p, fun _ _ => hp'⟩ hcont
  let S := D ∩ unionScore ⁻¹' {unionScore u}
  have hs : IsCompact S := hD.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hD.isClosed isClosed_singleton) inter_subset_left
  have he : IsExtreme ℝ D S := by
    refine ⟨inter_subset_left, ?_⟩
    rintro x hx y hy z hz ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨hx, show unionScore x = unionScore u from (hm hx).antisymm ?_⟩
    have hz' : unionScore (a • x + b • y) = unionScore u := hz.2
    have h := (unionScore_convex k d).2 (hpos hx) (hpos hy) ha.le hb.le hab
    rw [hz', smul_eq_mul, smul_eq_mul] at h
    apply le_of_mul_le_mul_left _ ha
    nlinarith [mul_le_mul_of_nonneg_left (hm hy) hb.le,
      congrArg (fun t : ℝ => t * unionScore u) hab]
  obtain ⟨A,hA⟩ := hs.extremePoints_nonempty ⟨u,hu,rfl⟩
  have h := he.extremePoints_subset_extremePoints hA
  unfold D at h
  rw [extremePoints_pi] at h
  exact ⟨A, fun i => h i (mem_univ _), fun B hB =>
    (hm (show B ∈ D from fun i _ => hB i)).trans_eq
      (show unionScore A = unionScore u from hA.1.2).symm⟩

/-- A vertex classification gives both the upper bound and the equality
condition for every tuple in the convex hull. -/
theorem union_vertex_transfer (k d : ℕ) [NeZero k] (E S : Set (Fin d → ℝ))
    (hp : ∀ x ∈ E, ∀ j, 0 < x j) (M : ℝ)
    (hv : ∀ A : Fin k → Fin d → ℝ, (∀ i, A i ∈ E) →
      unionScore A ≤ M ∧ (unionScore A = M → Injective A ∧ range A = S))
    (B : Fin k → Fin d → ℝ) (hb : ∀ i, B i ∈ convexHull ℝ E) :
    unionScore B ≤ M ∧ (unionScore B = M → Injective B ∧ range B = S) := by
  refine vertex_tuple_transfer E S unionScore M ?_ hv B hb
  apply (unionScore_convex k d).subset
  · intro A hA i j
    have H : Convex ℝ {x : Fin d → ℝ | 0 < x j} := by
      intro x hx y hy a b ha hb' hab
      change 0 < a*x j+b*y j
      rcases ha.eq_or_lt with he|hg
      · have eb : b = 1 := by linarith
        simpa [← he,eb] using (show 0 < y j from hy)
      exact add_pos_of_pos_of_nonneg (mul_pos hg hx) (mul_nonneg hb' (le_of_lt hy))
    exact convexHull_min (fun x hx => hp x hx j) H (hA i)
  · exact fun _ hx _ hy _ _ ha hb' h i => convex_convexHull ℝ E (hx i) (hy i) ha hb' h

end JointCuts
