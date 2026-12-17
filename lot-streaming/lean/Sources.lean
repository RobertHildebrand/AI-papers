import Mathlib.Algebra.BigOperators.Ring.Finset
import Reduction
namespace Reduction
open Finset
variable {m J : ℕ} (w : Fin J → ℕ) (B : ℕ)

def balanced (m : ℕ) := ∃ f : Fin J → Fin m, ∀ i, ∑ j with f j = i, w j = B

theorem fill (total : ∑ j, w j = m*B) : pack w B m ↔ balanced w B m := by
  constructor
  · rintro ⟨f,h⟩
    let L (i : Fin m) := ∑ j with f j = i, w j
    have le (i) : L i ≤ B := by unfold L; rw [sum_filter]; exact h i
    have sumL : ∑ i, L i = ∑ _i : Fin m, B := by
      unfold L
      rw [sum_fiberwise,total]; simp
    refine ⟨f,fun i => ?_⟩
    have sub := sum_le_sum (s := univ.erase i) (fun j _ => le j)
    rw [← sum_erase_add _ L (mem_univ i),← sum_erase_add _ (fun _ => B) (mem_univ i)] at sumL
    change L i = B
    have := le i
    omega
  · rintro ⟨f,h⟩
    exact ⟨f,fun i => by rw [← sum_filter, h]⟩

-- The input is the standard equal-sum, two-labelled-groups version of PARTITION.
theorem partition {allowed : ℝ → Prop} (one : allowed 1)
    (hj : 0 < J) (total : ∑ j, w j = 2*B) :
    Split allowed (dur w B 2) 2 (B+1) (C B 2 J+B) ↔ balanced w B 2 :=
  (reduction w B one hj).trans (fill w B total)

def triples (m : ℕ) := ∃ f : Fin J → Fin m, ∀ i,
  (univ.filter (fun j => f j = i)).card = 3 ∧ ∑ j with f j = i, w j = B

theorem threePartition {allowed : ℝ → Prop} (one : allowed 1)
    (hm : 0 < m) (hj : J = 3*m) (total : ∑ j, w j = m*B)
    (range : ∀ j, B < 4*w j ∧ 2*w j < B) :
    Split allowed (dur w B m) m (B+1) (C B m J+B) ↔ triples w B m := by
  rw [reduction w B one (by omega),fill w B total]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f,fun i => ⟨?_,h i⟩⟩
    let s := univ.filter (fun j => f j = i)
    have lo := sum_le_sum (s := s) (fun j _ => (show B+1 ≤ 4*w j from (range j).1))
    have hi := sum_le_sum (s := s) (fun j _ => (show 2*w j+1 ≤ B from (range j).2))
    have e : ∑ j ∈ s, w j = B := h i
    have hp : 0 < B := by have := range ⟨0,by omega⟩; omega
    simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,e] at lo hi
    change s.card = 3
    by_cases l : 4 ≤ s.card
    · have := Nat.mul_le_mul_right B l
      nlinarith
    by_cases r : s.card ≤ 2
    · have := Nat.mul_le_mul_right B r
      nlinarith
    omega
  · rintro ⟨f,h⟩
    exact ⟨f,fun i => (h i).2⟩

theorem outputBound (hj : 0 < J) (hw : ∀ j, 0 < w j ∧ w j ≤ 2*B) :
    Fintype.card (Jobs m J) = m+J ∧ B+1 ≤ C B m J+B ∧
    ∀ x, 0 < dur w B m x ∧ dur w B m x ≤ (m+J)*(B+2)+B := by
  have h := Nat.mul_le_mul_right (B+2) (show 1 ≤ m+J by omega)
  unfold C R
  refine ⟨by simp [Jobs],by omega,?_⟩
  rintro (i|j)
  · have e := length w B i
    have l := long w B hj i
    unfold C R at e
    omega
  · change 0 < w j ∧ w j ≤ _
    have := hw j
    omega
#print axioms partition
#print axioms threePartition
#print axioms outputBound
end Reduction
