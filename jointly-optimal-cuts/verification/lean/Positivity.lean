import Prefix

open Std Lean.Grind
namespace JointCuts
attribute [local instance] Semiring.natCast Ring.intCast
section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Repeated addition, requiring no group structure beyond the stated hypotheses. -/
def repeatAdd {G : Type} (add : G → G → G) (zero x : G) : Nat → G
  | 0 => zero
  | n+1 => add (repeatAdd add zero x n) x

 theorem subadd_multiples {G : Type} (add : G → G → G) (zero x : G)
    (p : G → R) (hz : p zero = 0)
    (hs : ∀ u v, p (add u v) ≤ p u+p v) (n : Nat) :
    p (repeatAdd add zero x n) ≤ (n : R)*p x := by
  induction n with
  | zero => simp [repeatAdd, hz, Semiring.natCast_zero, Semiring.zero_mul]
  | succ n ih =>
    have hh := hs (repeatAdd add zero x n) x
    simp only [repeatAdd, Semiring.natCast_add, Semiring.natCast_one]
    grind

/-- Uniform positivity given a bounded multiple reaching the right-hand side.
The prime-order generation theorem is an explicit hypothesis, not an axiom. -/
theorem uniform_positivity_of_reach {G : Type} (add : G → G → G)
    (zero b x : G) (p : G → R) (q : Nat) (hq : 2 ≤ q)
    (hz : p zero = 0) (hb : p b = 1) (hn : 0 ≤ p x)
    (hs : ∀ u v, p (add u v) ≤ p u+p v)
    (hreach : ∃ m : Nat, 1 ≤ m ∧ m ≤ q-1 ∧ repeatAdd add zero x m = b) :
    1 / ((q-1 : Nat) : R) ≤ p x := by
  obtain ⟨m,hm,hbound,hmb⟩ := hreach
  have hrep := subadd_multiples add zero x p hz hs m
  rw [hmb, hb] at hrep
  have hc : (m : R) ≤ ((q-1 : Nat) : R) :=
    OrderedRing.natCast_le_natCast_of_le m (q-1) hbound
  have hmul := OrderedRing.mul_le_mul_of_nonneg_right hc hn
  have ht : (1 : R) ≤ ((q-1 : Nat) : R)*p x := by grind only
  have hp : (0 : R) < ((q-1 : Nat) : R) :=
    OrderedRing.pos_natCast_of_pos (q-1) (by omega)
  have hi : (0 : R) ≤ (((q-1 : Nat) : R))⁻¹ := by
    have := Field.IsOrdered.inv_pos_iff.mpr hp
    grind only
  have hh := OrderedRing.mul_le_mul_of_nonneg_left ht hi
  have hne : ((q-1 : Nat) : R) ≠ 0 := by grind only
  simpa [← Semiring.mul_assoc, Field.inv_mul_cancel hne, Semiring.one_mul,
    Semiring.mul_one, Field.div_eq_mul_inv] using hh

end OrderedField
#print axioms subadd_multiples
#print axioms uniform_positivity_of_reach
end JointCuts
