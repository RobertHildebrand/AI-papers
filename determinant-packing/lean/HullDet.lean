import Signed
open MeasureTheory Delta Set Matrix
open scoped Topology
noncomputable section
namespace Radial
variable {n m : ℕ} {D : ℝ}

theorem signed_det (a : Fin m → V n) (hd : 0 ≤ D)
    (bound : ∀ f, |(rows a f).det| ≤ D) (B : Sq n) (hb : ∀ i, B i ∈ signed a) :
    |B.det| ≤ D := by
  suffices ∀ s : Finset (Fin n), ∀ C : Sq n, (∀ i ∈ s, C i ∈ signed a) →
      (∀ i ∉ s, C i ∈ range a) → |C.det| ≤ D from
    this Finset.univ B (fun i _ => hb i) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro C _ hc
    choose f hf using fun i => (show ∃ j, a j = C i from hc i (by simp))
    have e : rows a f = C := by ext i j; exact congrFun (hf i) j
    exact e ▸ bound f
  | @insert i s hi ih =>
    intro C hc hr
    have row (j : Fin m) : |(C.updateRow i (a j)).det| ≤ D := by
      apply ih
      · intro k hk
        have ne : k ≠ i := by rintro rfl; contradiction
        rw [updateRow_ne ne]
        exact hc k (Finset.mem_insert_of_mem hk)
      intro k hk
      by_cases eq : k = i
      · subst k
        simp
      rw [updateRow_ne eq]
      exact hr k (by simp [eq,hk])
    have sub : signed a ⊆ {v | |(C.updateRow i v).det| ≤ D} := by
      apply convexHull_min
      · rintro _ (rfl|⟨j,rfl⟩|⟨j,rfl⟩)
        · have h := det_updateRow_smul C i (0:ℝ) (C i)
          simp only [zero_smul,zero_mul] at h
          simpa [h] using hd
        · exact row j
        · change |(C.updateRow i (-a j)).det| ≤ D
          rw [← neg_one_smul ℝ (a j),det_updateRow_smul]
          simpa using row j
      intro x hx y hy r t hr' ht eq
      change |(C.updateRow i (r • x + t • y)).det| ≤ D
      rw [det_updateRow_add,det_updateRow_smul,det_updateRow_smul]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hr',abs_of_nonneg ht]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx hr')
        (mul_le_mul_of_nonneg_left hy ht)).trans_eq (by rw [← add_mul,eq,one_mul])
    have h : |(C.updateRow i (C i)).det| ≤ D := sub (hc i (by simp))
    rwa [updateRow_eq_self] at h

#print axioms signed_det
end Radial
