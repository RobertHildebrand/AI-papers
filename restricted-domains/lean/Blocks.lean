import Minima
open Finset Submodule
open scoped Classical
noncomputable section
namespace Grid
variable {J : Type} [Fintype J] {K : ℕ}
abbrev Col (l : J → List ℕ) := Σ j, Fin (l j).length
def mat (l : J → List ℕ) (j : J) (k : Col l) : ℤ :=
  if j = k.1 then (l k.1).get k.2 else 0

theorem list_total (l : List ℕ) : ∑ k, l.get k = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ k : Fin (l.length+1), (a::l).get k) = _
    rw [Fin.sum_univ_succ]; change a + (∑ k, l.get k) = a + l.sum; rw [ih]

theorem digits {l : List ℕ} {y : ℕ} (h : Digit K l y) :
    ∃ u : Fin l.length → ℕ, (∀ k, u k ≤ K) ∧ ∑ k, l.get k * u k = y := by
  induction h with
  | zero => exact ⟨0,by simp,by simp⟩
  | @next l y t w _ ht ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨Fin.cons t u,?_,?_⟩
    · intro k
      cases k using Fin.cases with
      | zero => simpa using ht
      | succ k => simpa using hu k
    change (∑ k : Fin (l.length+1), (w::l).get k * (Fin.cons t u : Fin (l.length+1) → ℕ) k) = _
    rw [Fin.sum_univ_succ]
    change w * t + (∑ k, l.get k * u k) = y + t * w
    rw [he]
    rw [mul_comm w,add_comm]

variable (l : J → List ℕ)
theorem mat_weight (j : J) : weight (mat l j) = (l j).sum := by
  rw [weight,Fintype.sum_sigma, sum_eq_single j]
  · simp [mat]
  · intro i _ h
    simp [mat,Ne.symm h]
  · simp

theorem mat_score (u : Col l → ℕ) (j : J) :
    form (vec (mat l j)) (emb u) = ↑(∑ k, (l j).get k * u ⟨j,k⟩) := by
  change (∑ k, (mat l j k:ℝ)*(u k:ℝ)) = _
  rw [Fintype.sum_sigma,sum_eq_single j]
  · simp [mat]
  · intro i _ h; simp [mat,Ne.symm h]
  · simp

omit [Fintype J] in
theorem component {s : Finset J} (a : ↥s → ℝ) (i : ↥s) (k : Fin (l i).length) :
    (∑ j : ↥s, a j • vec (mat l j)) ⟨i,k⟩ = a i * ((l i).get k:ℝ) := by
  rw [sum_apply,sum_eq_single i]
  · simp [vec,mat]
  · intro j _ h
    simp [vec,mat,show j.val ≠ i.val from fun e => h (Subtype.ext e)]
  · simp

omit [Fintype J] in
theorem mat_rank (s : Finset J) (hu : ∀ i ∈ s, 1 ∈ l i) :
    Module.finrank ℝ (rows (mat l) s) = s.card := by
  have li : LinearIndependent ℝ (fun i : ↥s => vec (mat l i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (hu i i.property)
    have e := component l a i k
    rw [ha,hk] at e
    simpa using e.symm
  rw [rows,Set.image_eq_range]
  simpa only [Fintype.card_coe] using finrank_span_eq_card li

theorem subtotal (z : Col l → ℤ) (i : J) :
    ∑ k, (z ⟨i,k⟩).natAbs ≤ weight z := by
  rw [weight,Fintype.sum_sigma]
  exact single_le_sum (f:=fun j => ∑ k, (z ⟨j,k⟩).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

