import DLP
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

def bill (q : J → ℕ) (d : J → J) (M : ℕ) {l : J → ℕ} (u : Pts l) (x : J → ℝ) (j : J) :=
  ∑ i ∈ univ.filter (fun i => d i = j), (M:ℝ)*charge (q i) (u i).val (x i)

def place (q : J → ℕ) (d : J → J) (M : ℕ) {l : J → ℕ} (u : Pts l) (x : J → ℝ) :=
  fun j => drift (q j) (u j).val (x j) + M*(bump q j:ℝ) - bill q d M u x j

def tiltK (r : J → ℝ) (d : J → J) (M : ℕ) {l : J → ℕ} (k : Pts l) :=
  fun i => r i + 3*(k i).val * ((M:ℝ)*r (d i))

theorem eval_many (q l : J → ℕ) (d : J → J) (M : ℕ) (k u : Pts l)
    (r x : J → ℝ) (hd : ∀ i, l (d i) = 1) :
    form (tiltK r d M k) (place q d M u x) =
      (∑ i, tiltK r d M k i * (M*(bump q i:ℝ))) +
      ∑ i, (tiltK r d M k i * drift (q i) (u i).val (x i) -
        ((M:ℝ)*r (d i))*charge (q i) (u i).val (x i)) := by
  let a := tiltK r d M k
  have aux : ∑ j, a j * bill q d M u x j =
      ∑ i, ((M:ℝ)*r (d i))*charge (q i) (u i).val (x i) := by
    rw [← sum_fiberwise univ d (fun i => ((M:ℝ)*r (d i))*charge (q i) (u i).val (x i))]
    apply sum_congr rfl
    intro j _
    unfold bill
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← (mem_filter.mp hi).2]
    simp only [a,tiltK,zero_at (hd i) k,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    ring
  change (∑ i, a i * (drift (q i) (u i).val (x i) + M*(bump q i:ℝ) - bill q d M u x i)) = _
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,aux]
  unfold a
  ring

theorem weighted (q x s t : ℝ) (hq : 0 < q) (hx : 0 ≤ x) (hu : x < q)
    (k l : ℕ) (h : (k = 0 ∧ l = 0) ∨ (0 < t ∧ 0 ≤ s ∧ s ≤ t)) :
    let f := fun a : ℕ => (s + 3*(k:ℝ)*t)*drift q a x - t*charge q a x
    let b := s*x+(4*q*k*s+6*q*(k:ℝ)^2*t)
    f l ≤ b ∧ (k ≠ l → f l < b) := by
  rcases h with ⟨rfl,rfl⟩|⟨ht,hs,hst⟩
  · simp [charge,drift]
  have hh := separate q x (s/t) hq hx hu (div_nonneg hs ht.le) ((div_le_one ht).mpr hst) k l
  dsimp only
  constructor
  · have he := mul_le_mul_of_nonneg_left hh.1 ht.le
    field_simp at he
    linarith
  · intro ne
    have he := mul_lt_mul_of_pos_left (hh.2 ne) ht
    field_simp at he
    linarith
end Sector
