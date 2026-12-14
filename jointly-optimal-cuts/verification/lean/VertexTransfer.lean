import Mathlib

open Set Function
namespace JointCuts

/-- For a convex objective on a product of convex hulls, a unique winning
vertex set with no repetitions excludes every other maximizing tuple.
Only the upper bound and its equality condition on vertex tuples are needed. -/
theorem vertex_tuple_transfer {k d : ℕ} (E S : Set (Fin d → ℝ))
    (F : (Fin k → Fin d → ℝ) → ℝ) (M : ℝ)
    (hc : ConvexOn ℝ {x | ∀ i, x i ∈ convexHull ℝ E} F)
    (hv : ∀ x, (∀ i, x i ∈ E) →
      F x ≤ M ∧ (F x = M → Injective x ∧ range x = S))
    (x : Fin k → Fin d → ℝ) (hx : ∀ i, x i ∈ convexHull ℝ E) :
    F x ≤ M ∧ (F x = M → Injective x ∧ range x = S) := by
  let P := convexHull ℝ E
  let good := fun y => F y ≤ M ∧ (F y = M → Injective y ∧ range y = S)
  have step (y : Fin k → Fin d → ℝ) (hy : ∀ i, y i ∈ P) (i : Fin k) :
      Convex ℝ {v | v ∈ P ∧ good (update y i v)} := by
    intro u hu v hv' a b ha hb hab
    have hP (w) (hw : w ∈ P) : ∀ j, update y i w j ∈ P := by
      intro j
      by_cases h : j = i
      · subst j; simpa
      · rw [update_of_ne h]; exact hy j
    have eq : a • update y i u + b • update y i v = update y i (a • u + b • v) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp only [Pi.add_apply, Pi.smul_apply, update_of_ne h, ← add_smul, hab, one_smul]
    have bound := hc.2 (hP u hu.1) (hP v hv'.1) ha hb hab
    rw [eq, smul_eq_mul, smul_eq_mul] at bound
    have h1 := hu.2.1
    have h2 := hv'.2.1
    have hM : a*M+b*M = M := by rw [← add_mul, hab, one_mul]
    refine ⟨convex_convexHull ℝ E hu.1 hv'.1 ha hb hab,
      bound.trans ((add_le_add (mul_le_mul_of_nonneg_left h1 ha)
        (mul_le_mul_of_nonneg_left h2 hb)).trans_eq hM), ?_⟩
    intro he
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab
      subst b
      simp only [zero_smul, one_smul, zero_add] at he ⊢
      exact hv'.2.2 he
    rcases hb.eq_or_lt with rfl | hb'
    · simp only [add_zero] at hab
      subst a
      simp only [zero_smul, one_smul, add_zero] at he ⊢
      exact hu.2.2 he
    have eu := hu.2.2 (h1.antisymm (le_of_mul_le_mul_left (by
      linarith [mul_le_mul_of_nonneg_left h2 hb]) ha'))
    have ev := hv'.2.2 (h2.antisymm (le_of_mul_le_mul_left (by
      linarith [mul_le_mul_of_nonneg_left h1 ha]) hb'))
    have hm : update y i u i ∈ range (update y i v) := by
      rw [ev.2, ← eu.2]; exact mem_range_self _
    obtain ⟨j,hj⟩ := hm
    have huv : u = v := by
      by_cases h : j = i
      · subst j; simpa using hj.symm
      · have heq : update y i u j = update y i u i := by
          rw [← hj, update_of_ne h, update_of_ne h]
        exact (h (eu.1 heq)).elim
    rw [← huv, ← add_smul, hab, one_smul]
    exact eu
  have extend (s : Finset (Fin k)) (y : Fin k → Fin d → ℝ) (hy : ∀ i, y i ∈ P)
      (hout : ∀ i, i ∉ s → y i ∈ E) : good y := by
    induction s using Finset.induction_on generalizing y with
    | empty => exact hv y (fun i => hout i (by simp))
    | @insert i s _ ih =>
      have sub : E ⊆ {v | v ∈ P ∧ good (update y i v)} := by
        intro v hv'
        refine ⟨subset_convexHull ℝ E hv', ih _ ?_ ?_⟩
        · intro j
          by_cases h : j = i
          · subst j; rw [update_self]; exact subset_convexHull ℝ E hv'
          · rw [update_of_ne h]; exact hy j
        · intro j hj
          by_cases h : j = i
          · subst j; rwa [update_self]
          · rw [update_of_ne h]; exact hout j (by simp [h,hj])
      have t := (convexHull_min sub (step y hy i) (hy i)).2
      rwa [update_eq_self] at t
  exact extend Finset.univ x hx (by simp)

end JointCuts
