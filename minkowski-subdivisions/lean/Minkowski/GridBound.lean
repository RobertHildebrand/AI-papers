import Minkowski.Braid
import Mathlib.NumberTheory.Chebyshev
namespace Minkowski.Chains

theorem double_exponential {m k Q : ℕ} (cg : CommonGrid k Q) (hq : 0 < Q)
    (dim : 6*m ≤ k) (hk : 0 < k) : 2^(2^m) ≤ (2^m+1)*Q := by
  have dvd : Nat.lcmUpto (2^m) ∣ Q := by
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    exact common_divisibility cg lo hi dim hk
  exact (Chebyshev.two_pow_le_mul_lcmUpto _).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hq dvd))
end Minkowski.Chains
