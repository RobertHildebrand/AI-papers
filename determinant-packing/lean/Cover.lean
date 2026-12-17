import Dyadic
open Finset
namespace Corners
open Dyadic
variable {n : ℕ} {G : Type} [AddCommGroup G]
/-- The unrounded box criterion. -/
theorem midpoint (φ : Vec n →+ G) (s : Vec n) :
    (∀ a b : Vec n, φ a = φ s → φ b = φ s → a+b = s+s → a = s) ↔
      Set.InjOn φ (Set.Iic s) := by
  constructor
  · intro h a ha b hb he
    change a ≤ s at ha
    change b ≤ s at hb
    have sub (u : Vec n) (hu : u ≤ s) : s - u + u = s :=
      funext fun i => Nat.sub_add_cancel (hu i)
    have A : φ (s-b+a) = φ s := by rw [map_add, he, ← map_add, sub b hb]
    have B : φ (s-a+b) = φ s := by rw [map_add, ← he, ← map_add, sub a ha]
    have C := h _ _ A B (by rw [add_add_add_comm, _root_.add_comm a b,
        add_add_add_comm, sub b hb, sub a ha])
    exact add_left_cancel (C.trans (sub b hb).symm)
  · intro h a b ha _ eq
    have L : a - s ≤ s := by
      intro i
      have w := congrFun eq i
      simp only [Pi.add_apply] at w
      change a i - s i ≤ s i
      omega
    have R : s - a ≤ s := fun _ => Nat.sub_le _ _
    have S : a - s + s = s - a + a := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    have H := congrArg φ S
    rw [map_add, map_add, ha] at H
    have K := h L R (add_right_cancel H)
    ext i
    have u := congrFun K i
    simp only [Pi.sub_apply] at u
    omega

/-- Aggregate finite test functions. The weights are absorbed into the scores. -/
theorem cover {α β : Type} [Fintype β] (F : Finset α)
    (score : α → Fin n → β → ℝ) (cost : Fin n → β → ℝ)
    (D : ℝ) (pos : 0 < D)
    (test : ∀ y : Fin n → β, ∑ x ∈ F, ∏ i, score x i (y i) ≤ ∏ i, cost i (y i))
    (lb : ∀ x ∈ F, 1 ≤ D * ∏ i, ∑ j, score x i j) :
    (F.card : ℝ) ≤ D * ∏ i, ∑ j, cost i j := by
  classical
  have e := sum_le_sum lb
  rw [sum_const, nsmul_eq_mul, _root_.mul_one, ← mul_sum] at e
  refine e.trans (mul_le_mul_of_nonneg_left ?_ pos.le)
  simp_rw [Fintype.prod_sum]
  rw [sum_comm]
  exact sum_le_sum fun y _ => test y
#print axioms midpoint
#print axioms cover
end Corners
