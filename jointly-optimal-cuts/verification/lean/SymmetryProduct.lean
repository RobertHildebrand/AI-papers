import Mathlib
open scoped BigOperators
namespace JointCuts

/-- Pairing an odd-length symmetric coefficient vector leaves a middle factor 1/2. -/
theorem symmetric_internal_product (n : ℕ) (p : Fin (n+(n+1)) → ℝ)
    (hsym : ∀ i, p i+p (Fin.rev i)=1) :
    (∏ i, p i) = (1/2 : ℝ)*∏ i : Fin n, p (Fin.castAdd (n+1) i)*(1-p (Fin.castAdd (n+1) i)) := by
  let mid : Fin (n+(n+1)) := Fin.natAdd n (0 : Fin (n+1))
  have hmidrev : Fin.rev mid=mid := by apply Fin.ext; simp [mid, Fin.rev]
  have hmid : p mid=1/2 := by have := hsym mid; rw [hmidrev] at this; linarith
  rw [Fin.prod_univ_add, Fin.prod_univ_succ]
  change (∏ i : Fin n, p (Fin.castAdd (n+1) i))*
    (p mid*∏ i : Fin n, p (Fin.natAdd n i.succ)) = _
  rw [hmid]
  have hrev (i : Fin n) : Fin.rev (Fin.castAdd (n+1) (Fin.rev i)) = Fin.natAdd n i.succ := by
    apply Fin.ext
    simp [Fin.rev]
    omega
  have hpair (i : Fin n) : p (Fin.natAdd n i.succ) = 1-p (Fin.castAdd (n+1) (Fin.rev i)) := by
    have h := hsym (Fin.castAdd (n+1) (Fin.rev i))
    rw [hrev] at h
    linarith
  have hp : (∏ i : Fin n, p (Fin.natAdd n i.succ)) =
      ∏ i : Fin n, (1-p (Fin.castAdd (n+1) i)) := by
    simp_rw [hpair]
    exact Equiv.prod_comp (Fin.revPerm) (fun i : Fin n => 1-p (Fin.castAdd (n+1) i))
  rw [hp, Finset.prod_mul_distrib]
  ring

/-- Adding the normalized endpoint coefficient one leaves the polynomial unchanged. -/
theorem symmetric_full_product (n : ℕ) (p : Fin (n+(n+1)) → ℝ)
    (hsym : ∀ i, p i+p (Fin.rev i)=1) :
    (∏ i, p i)*1 = (1/2 : ℝ)*∏ i : Fin n, p (Fin.castAdd (n+1) i)*(1-p (Fin.castAdd (n+1) i)) := by
  simpa using symmetric_internal_product n p hsym

#print axioms symmetric_internal_product
end JointCuts
