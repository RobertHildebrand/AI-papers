import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix
namespace Minkowski
/-- The sufficient direction of the Ghouila-Houri criterion. A signing w is
specified by requiring |w| = |c| for each input c with entries in 0,±1. -/
def CanSign {ι κ : Type*} (M : Matrix ι κ ℤ) :=
  ∀ (n : ℕ) (f : Fin n → ι), Function.Injective f → ∀ c : Fin n → ℤ, (∀ i, |c i| ≤ 1) →
    ∃ w : Fin n → ℤ, (∀ i, |w i| = |c i|) ∧ ∀ j, |∑ i, w i * M (f i) j| ≤ 1

private theorem signed_det {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (cof : ∀ i, |A.adjugate 0 i| ≤ 1) (w : Fin (n+1) → ℤ)
    (hw : ∀ i, |w i| = |A.adjugate 0 i|)
    (bd : ∀ j, |∑ i, w i * A i j| ≤ 1) : |A.det| ≤ 1 := by
  let c := A.adjugate 0
  let b := w ᵥ* A
  have bdef (j) : b j = ∑ i, w i * A i j := rfl
  have adj (j) : (∑ i, c i * A i j) = if 0 = j then A.det else 0 := by
    change (A.adjugate * A) 0 j = _
    rw [adjugate_mul,Matrix.smul_apply,one_apply]
    simp
  have off (j) (hj : j ≠ 0) : b j = 0 := by
    have h := adj j
    rw [ite_eq_right (Ne.symm hj)] at h
    have even : 2 ∣ b j - ∑ i, c i * A i j := by
      rw [bdef,← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro i _
      rw [← sub_mul]
      have e : |w i| = |c i| := hw i
      have d : 2 ∣ w i - c i := by
        rcases abs_eq_abs.mp e with q|q <;> omega
      exact dvd_mul_of_dvd_left d _
    rw [h,sub_zero] at even
    have bound : |b j| ≤ 1 := bd j
    have q := abs_le.mp bound
    omega
  by_cases h : ∀ i, c i = 0
  · have d := adj 0
    simp [h] at d
    simp [← d]
  push Not at h
  obtain ⟨i,hi⟩ := h
  have unit : |w i| = 1 := by
    rw [hw]
    have hh : |c i| ≤ 1 := cof i
    change |c i| = 1
    have u := abs_pos.mpr hi
    omega
  have e : b 0 * c i = A.det * w i := by
    calc
      _ = ∑ j, b j * A.adjugate j i := by
        rw [Finset.sum_eq_single 0]
        · intro j _ hj; rw [off j hj,zero_mul]
        · simp
      _ = (w ᵥ* A ᵥ* A.adjugate) i := rfl
      _ = _ := by rw [vecMul_vecMul,mul_adjugate,vecMul_smul,vecMul_one]; rfl
  have q := congrArg abs e
  rw [abs_mul,abs_mul,unit,mul_one] at q
  rw [← q]
  exact mul_le_one₀ (bd 0) (abs_nonneg _) (cof i)

theorem CanSign.tu {ι κ : Type*} {M : Matrix ι κ ℤ} (h : CanSign M) :
    M.IsTotallyUnimodular := by
  have bound (n : ℕ) (f : Fin n → ι) (g : Fin n → κ)
      (hf : Function.Injective f) (hg : Function.Injective g) :
      |(M.submatrix f g).det| ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      let A := M.submatrix f g
      have cof (i) : |A.adjugate 0 i| ≤ 1 := by
        rw [adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow]
        unfold A
        rw [submatrix_submatrix]
        simpa using ih (f ∘ i.succAbove) (g ∘ (0 : Fin (n+1)).succAbove) (hf.comp Fin.succAbove_right_injective) (hg.comp Fin.succAbove_right_injective)
      obtain ⟨w,hw,b⟩ := h _ f hf _ cof
      exact signed_det A cof w hw (fun j => b (g j))
  intro n f g hf hg
  have e := abs_le.mp (bound n f g hf hg)
  have choices : (M.submatrix f g).det = 0 ∨ (M.submatrix f g).det = 1 ∨
      (M.submatrix f g).det = -1 := by omega
  rcases choices with h0|h1|hn
  · exact ⟨0,by simp [h0]⟩
  · exact ⟨1,by simp [h1]⟩
  · exact ⟨-1,by simp [hn]⟩
end Minkowski
