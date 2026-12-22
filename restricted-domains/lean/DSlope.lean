import DCube
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

def coeff (a w x : I → ℝ) (k : I → ℕ) : Option I → ℝ
  | none => 1
  | some i => (k i:ℝ) - a i + 2*w i*x i

def liftZ (k : I → ℕ) (x : I → ℕ) (z : ℤ) : Option I → ℝ
  | none => (z:ℝ) - ∑ i, (k i:ℝ) * x i
  | some i => x i

omit [DecidableEq I] in
theorem identity_score (a w u : I → ℝ) (k : I → ℕ) (x : I → ℕ) (z : ℤ) :
    form (coeff a w u k) (liftZ k x z) = score a w u (fun i => x i) z := by
  change ∑ i, coeff a w u k i * liftZ k x z i = _
  rw [Fintype.sum_option]
  simp only [coeff,liftZ,one_mul,score]
  have h : (∑ i, ((k i:ℝ) - a i + 2*w i*u i)*x i) =
      (∑ i, (k i:ℝ)*x i) - ∑ i, (a i-2*w i*u i)*x i := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _; ring
  rw [h];ring

theorem small_curve (N H b Q C x : ℝ)
    (hn : 0 < N) (hh : 0 < H) (_hb : 0 < b) (hq : 0 < Q)
    (hc : 1 ≤ C) (sq : H*b ≤ 4*Q^2) (hx : x ≤ b/(16*C)) :
    2*(N/C/Q^2)*x ≤ N/H := by
  have pc : 0 < C := by linarith
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*(N/C/Q^2))).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ C^2 by nlinarith)
    (sq_nonneg Q)]

omit [Fintype I] in
theorem tune (j : I) (N : ℕ) (b : I → ℕ) (hb : ∀ i, 0 < b i)
    (le : ∀ i, b i ≤ N) :
    ∃ k : I → ℕ, (∀ i, 1 ≤ k i) ∧ (∀ i, (k i:ℝ)*b i ≤ 5*N) ∧
      (∀ i, i ≠ j → k i = 1) ∧ 4*(N:ℝ)/b j ≤ k j := by
  have hp : 0 < (b j:ℝ) := by exact_mod_cast hb j
  have hm : (b j:ℝ) ≤ N := by exact_mod_cast le j
  let L := ⌈4*(N:ℝ)/b j⌉₊
  have lo : 4*(N:ℝ)/b j ≤ L := Nat.le_ceil _
  have hi : (L:ℝ) < 4*(N:ℝ)/b j + 1 := Nat.ceil_lt_add_one (by positivity)
  let k := fun i => if i = j then L else 1
  refine ⟨k,?_,?_,fun i hi => if_neg hi,by simpa [k] using lo⟩
  · intro i
    by_cases e : i = j
    · have ll : (1:ℝ) ≤ L := le_trans ((le_div_iff₀ hp).mpr (by linarith)) lo
      simp only [k,e,if_true]
      exact_mod_cast ll
    simp [k,e]
  · intro i
    by_cases e : i = j
    · simp only [k,e,if_true]
      have h' := (lt_div_iff₀ hp).mp (show (L:ℝ)-1 < 4*(N:ℝ)/b j by linarith)
      linarith
    have h' : (b i:ℝ) ≤ N := by exact_mod_cast le i
    simp only [k,if_neg e,Nat.cast_one,one_mul]
    linarith [Nat.cast_nonneg (α:=ℝ) N]

omit [DecidableEq I] in
theorem band (N : ℕ) (C : ℝ) (hc : C = 8*((Fintype.card I:ℝ)+1))
    (b k : I → ℕ) (budget : ∀ i, (k i:ℝ)*b i ≤ 5*N)
    (x : I → ℕ) (hx : ∀ i, (x i:ℝ) ≤ b i/(16*C)) :
    ∑ i, (k i:ℝ)*x i ≤ N/4 := by
  have cp : 0 < C := by rw [hc];positivity
  have bound (i : I) : (k i:ℝ)*x i ≤ 5*N/(16*C) := by
    refine (mul_le_mul_of_nonneg_left (hx i) (by positivity : 0 ≤ (k i:ℝ))).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (budget i) (by positivity)
  refine (sum_le_sum (s:=univ) (fun i _ => bound i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 16*C),hc]
  nlinarith [Nat.cast_nonneg (α:=ℝ) N]
end Sector
