import Mathlib
import Prefix
import Positivity

namespace JointCuts

/-- The previously checked prefix theorem instantiated with Mathlib's real numbers. -/
theorem nine_prefix_real (p : ℕ → ℝ) (d L : ℕ) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hL : 2 ≤ L ∧ L ≤ 10)
    (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    ((L : ℝ)*((L : ℝ)+1)/2-1)/(d : ℝ) ≤ prefixTotal p (L-1) :=
  nine_prefix_div p d L hd he hL hz hone hs

/-- Prime-order generation, including the required upper bound on the multiplier. -/
theorem prime_reach (q : ℕ) [Fact q.Prime] (b x : ZMod q)
    (hb : b ≠ 0) (hx : x ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ q-1 ∧ repeatAdd (·+·) 0 x m = b := by
  let y : ZMod q := b / x
  have hy : y ≠ 0 := div_ne_zero hb hx
  have hv : y.val ≠ 0 := by
    intro h
    apply hy
    have hc := ZMod.natCast_zmod_val y
    simpa [h] using hc.symm
  refine ⟨y.val, by omega, by have := ZMod.val_lt y; omega, ?_⟩
  have hr : ∀ n, repeatAdd (·+·) 0 x n = (n : ZMod q)*x := by
    intro n
    induction n with
    | zero => simp [repeatAdd]
    | succ n ih => simp [repeatAdd, ih, Nat.cast_add, add_mul]
  rw [hr, ZMod.natCast_zmod_val]
  exact div_mul_cancel₀ b hx

/-- Lemma 2.1 for functions satisfying the standard minimal-function conditions. -/
theorem uniform_positivity_prime (q : ℕ) [Fact q.Prime] (b x : ZMod q)
    (hb : b ≠ 0) (hx : x ≠ 0) (p : ZMod q → ℝ)
    (hz : p 0 = 0) (hone : p b = 1) (hn : ∀ z, 0 ≤ p z)
    (hs : ∀ u v, p (u+v) ≤ p u+p v) :
    1 / ((q-1 : ℕ) : ℝ) ≤ p x :=
  uniform_positivity_of_reach (·+·) 0 b x p q (Fact.out : q.Prime).two_le
    hz hone (hn x) hs (prime_reach q b x hb hx)

/-- Symmetry and zero normalization supply the right-hand-side normalization. -/
theorem uniform_positivity_minimal_conditions (q : ℕ) [Fact q.Prime]
    (b x : ZMod q) (hb : b ≠ 0) (hx : x ≠ 0) (p : ZMod q → ℝ)
    (hz : p 0 = 0) (hn : ∀ z, 0 ≤ p z)
    (hs : ∀ u v, p (u+v) ≤ p u+p v)
    (hsym : ∀ z, p z+p (b-z)=1) :
    1 / ((q-1 : ℕ) : ℝ) ≤ p x := by
  have hone : p b = 1 := by simpa [hz] using hsym 0
  exact uniform_positivity_prime q b x hb hx p hz hone hn hs

#print axioms uniform_positivity_minimal_conditions
#print axioms nine_prefix_real
#print axioms prime_reach
#print axioms uniform_positivity_prime
end JointCuts
