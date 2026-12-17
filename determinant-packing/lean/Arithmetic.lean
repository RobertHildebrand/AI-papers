import Imports
namespace Arithmetic
open Finset
def prob (r k : ℕ) : ℚ := ∏ i ∈ range k, (1 - (2:ℚ)^i / 2^r)
def multiplier : ℚ :=
  (∑ a ∈ range 8, ∑ b ∈ range (min a 2 + 1),
      (a.choose b : ℚ) * Nat.choose 26 a * 2^b * prob 2 b * prob 7 a / prob 7 b) / 4^9
set_option maxHeartbeats 3000000 in
theorem mean26 : multiplier = 959192618806361 / 17592186044416 := by
  norm_num [multiplier, prob, sum_range_succ, prod_range_succ, Nat.choose]
theorem ratio26 :
    ((2 * multiplier / 26) * (7*4^13 / (22 * Nat.choose 26 13)) )^2 *
      (1/26) * (25/26)^25 * (99995/100000)^50 > (103/100:ℚ)^2 := by
  rw [mean26, show Nat.choose 26 13 = 10400600 by decide +kernel]
  norm_num
theorem proportion : (1486250:ℕ)^37 * 1679731^3 < 1500000^40 := by norm_num
#print axioms mean26#print axioms ratio26
#print axioms proportion
end Arithmetic
