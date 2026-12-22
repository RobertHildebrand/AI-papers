import ETile
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]
def dilation (J : Type) [Fintype J] (M : ℕ) := M*9*Fintype.card J+4
theorem place_mem (q l : J → ℕ) (d : J → J) (M : ℕ)
    (hc : ∀ i, 1 < l i → q i*l i^2 ≤ q (d i))
    (k : Pts l) {x : J → ℝ} (hx : x ∈ rect q) :
    place q d M k x ∈ rect (fun i => dilation J M * (q i*l i)) := by
  obtain ⟨u,hu,rfl⟩ := (mem_rect _).mp hx
  let p := fun i => 6*q i*(k i).val^2+3*(k i).val*u i
  have bd (i : J) : p i ≤ 9 * q (d i) := by
    by_cases h : (k i).val = 0
    · simp [p,h]
    have e := (k i).isLt
    have e1 : 1 < l i := by omega
    have e2 : q i * (k i).val^2 ≤ q (d i) := (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left e.le 2)).trans (hc i e1)
    have e3 : (k i).val*u i ≤ q i * (k i).val^2 := by
      rw [mul_comm]
      exact Nat.mul_le_mul (hu i).le (by nlinarith [show 1 ≤ (k i).val by omega])
    unfold p; nlinarith
  let g := fun j => ∑ i ∈ univ.filter (fun i => d i = j), M*p i
  have hsum (j) : g j ≤ M*bump q j := by
    have a : g j ≤ ∑ _i : J, M*(9*q j) := by
      apply le_trans _ (sum_le_sum_of_subset (filter_subset (fun i => d i = j) univ))
      apply sum_le_sum
      intro i hi
      exact Nat.mul_le_mul_left M (by simpa [(mem_filter.mp hi).2] using bd i)
    simp only [sum_const,card_univ,smul_eq_mul] at a
    exact a.trans (le_of_eq (by unfold bump;ring))
  let v := fun i => u i + 4*q i*(k i).val + (M*bump q i - g i)
  refine (mem_rect _).mpr ⟨v,?_,?_⟩
  · intro i
    have hh := Nat.mul_le_mul_left (q i) (show (k i).val+1 ≤ l i from (k i).isLt)
    have hl := Nat.le_mul_of_pos_right (q i) (show 0 < l i from Nat.zero_lt_of_lt (k i).isLt)
    have hb := Nat.mul_le_mul_left (M*9*Fintype.card J) hl
    have ho : M*bump q i - g i ≤ M*bump q i := Nat.sub_le _ _
    unfold v dilation
    unfold bump at *
    nlinarith [hu i]
  · ext i
    simp only [emb,v,place,Nat.cast_add,Nat.cast_sub (hsum i),Nat.cast_mul]
    simp [g,bill,p,drift,charge,emb]
    ring
end Sector
