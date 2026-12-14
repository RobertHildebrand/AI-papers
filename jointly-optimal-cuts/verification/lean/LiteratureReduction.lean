import RealCore

namespace JointCuts

/-- Finite residue-coordinate form of the standard minimal-function conditions.
This is not a formalized equivalence with minimal validity. -/
structure FiniteMinimalProfile (q b : ℕ) (p : ℕ → ℝ) : Prop where
  zero : p 0 = 0
  nonneg : ∀ i, i < q → 0 ≤ p i
  subadd : ∀ i j, i < q → j < q → p ((i+j)%q) ≤ p i+p j
  symmetry : ∀ i, i < q → p i+p ((b+q-i)%q) = 1

/-- Explicit literature input: finite-prime rearrangement, BCDSZ19 Theorem 3.1.
The permutation records preservation of the entire nonzero coefficient multiset.
No project axiom is declared: results below take this proposition as a hypothesis. -/
def BCDSZRearrangement : Prop :=
  ∀ (q b : ℕ), q.Prime → 0 < b → b < q →
    ∀ p : ℕ → ℝ, FiniteMinimalProfile q b p →
    ∃ (f : ℕ → ℝ) (σ : Equiv.Perm (Fin (q-1))),
      FiniteMinimalProfile q (q-1) f ∧
      (∀ i j, i ≤ j → j < q → f i ≤ f j) ∧
      (∀ i : Fin (q-1), f (i.val+1) = p ((σ i).val+1))

/-- The endpoint is derived from symmetry, not added to the literature input. -/
theorem rearranged_endpoint (q : ℕ) (hq : 1 < q) (f : ℕ → ℝ)
    (hf : FiniteMinimalProfile q (q-1) f) : f (q-1) = 1 := by
  have h := hf.symmetry 0 (by omega)
  have hm : (q-1+q-0)%q = q-1 := by
    simp only [Nat.sub_zero, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  simpa [hf.zero, hm] using h

/-- Modular subadditivity supplies the nonwrapping interface used by the packings. -/
theorem profile_nonwrapping (q b : ℕ) (hq : 0 < q) (f : ℕ → ℝ)
    (hf : FiniteMinimalProfile q b f) (i j : ℕ) (hij : i+j ≤ q-1) :
    f (i+j) ≤ f i+f j := by
  have hi : i < q := by omega
  have hj : j < q := by omega
  have hs : i+j < q := by omega
  simpa [Nat.mod_eq_of_lt hs] using hf.subadd i j hi hj

/-- All nine prefix bounds apply to any sorted minimal profile, unconditionally. -/
theorem profile_nine_prefix (q : ℕ) (hp : q.Prime) (hq : 61 ≤ q)
    (f : ℕ → ℝ) (hf : FiniteMinimalProfile q (q-1) f)
    (L : ℕ) (hL : 2 ≤ L ∧ L ≤ 10) :
    ((L : ℝ)*((L : ℝ)+1)/2-1)/((q-1 : ℕ) : ℝ) ≤ prefixTotal f (L-1) := by
  have he := hp.eq_two_or_odd
  exact nine_prefix_real f (q-1) L (by omega) (by omega) hL hf.zero
    (rearranged_endpoint q (by omega) f hf)
    (profile_nonwrapping q (q-1) (by omega) f hf)

/-- A permutation preserves the coefficient product without a volume assumption. -/
theorem rearrangement_product (q : ℕ) (p f : ℕ → ℝ)
    (σ : Equiv.Perm (Fin (q-1)))
    (hσ : ∀ i : Fin (q-1), f (i.val+1) = p ((σ i).val+1)) :
    (∏ i : Fin (q-1), f (i.val+1)) = ∏ i : Fin (q-1), p (i.val+1) := by
  simp_rw [hσ]
  exact Equiv.prod_comp σ (fun i : Fin (q-1) => p (i.val+1))

/-- The packing recurrence is exactly the sum of coordinates 2 through n+1. -/
theorem prefixTotal_eq_sum (f : ℕ → ℝ) (n : ℕ) :
    prefixTotal f n = ∑ i ∈ Finset.range n, f (i+2) := by
  induction n with
  | zero => simp [prefixTotal]
  | succ n ih => simp [prefixTotal, Finset.sum_range_succ, ih]

/-- Conditional sorted reduction with preserved product and improved prefixes.
Only the named rearrangement input is assumed; the nine-prefix inequalities and
transfer of a uniform coefficient lower bound are proved here. -/
theorem sorted_nine_prefix_reduction (literature : BCDSZRearrangement)
    (q b : ℕ) (hp : q.Prime) (hq : 61 ≤ q) (hb : 0 < b) (hbq : b < q)
    (p : ℕ → ℝ) (hpmin : FiniteMinimalProfile q b p)
    (A : ℝ) (hA : ∀ i, 1 ≤ i → i < q → A ≤ p i) :
    ∃ f : ℕ → ℝ,
      FiniteMinimalProfile q (q-1) f ∧
      (∀ i j, i ≤ j → j < q → f i ≤ f j) ∧
      (∏ i : Fin (q-1), f (i.val+1)) = (∏ i : Fin (q-1), p (i.val+1)) ∧
      (∀ i, 1 ≤ i → i < q → A ≤ f i) ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 10 →
        A+((L : ℝ)*((L : ℝ)+1)/2-1)/((q-1 : ℕ) : ℝ) ≤
          f 1+prefixTotal f (L-1)) := by
  obtain ⟨f, σ, hf, hmono, hσ⟩ := literature q b hp hb hbq p hpmin
  have hAf : ∀ i, 1 ≤ i → i < q → A ≤ f i := by
    intro i hi hiq
    let j : Fin (q-1) := ⟨i-1, by omega⟩
    have hj := hσ j
    have hjv : j.val+1 = i := by dsimp [j]; omega
    rw [hjv] at hj
    rw [hj]
    exact hA _ (by omega) (by have := (σ j).isLt; omega)
  refine ⟨f, hf, hmono, rearrangement_product q p f σ hσ, hAf, ?_⟩
  intro L hL hL'
  exact add_le_add (hAf 1 (by omega) (by omega))
    (profile_nine_prefix q hp hq f hf L ⟨hL,hL'⟩)

end JointCuts
