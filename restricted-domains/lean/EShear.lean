import DLP
import ERound
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I]

def skew (F : ℕ) (k : I → ℤ) (x : I → ℕ) (z : ℤ) : Option I → ℝ
  | none => ((z - ∑ i, k i * x i : ℤ) : ℝ)
  | some i => ((F*x i:ℕ):ℝ)

def direction (F : ℕ) (k : I → ℤ) (a w x : I → ℝ) : Option I → ℝ
  | none => 1
  | some i => ((k i:ℝ) - (a i - 2*w i*x i))/F

theorem skew_score (F : ℕ) (hF : 0 < F) (k : I → ℤ) (a w u : I → ℝ) (x : I → ℕ) (z : ℤ) :
    form (direction F k a w u) (skew F k x z) = score a w u (fun i => x i) z := by
  change ∑ i, direction F k a w u i * skew F k x z i = _
  rw [Fintype.sum_option]
  simp only [direction,skew,one_mul,score,Int.cast_sub,Int.cast_sum,Int.cast_mul,
    Int.cast_natCast,Nat.cast_mul]
  have h : (∑ i, ((k i:ℝ)-(a i-2*w i*u i))/F*(F*(x i:ℝ))) =
      (∑ i, (k i:ℝ)*x i) - ∑ i, (a i-2*w i*u i)*x i := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have : (F:ℝ) ≠ 0 := by positivity
    field_simp
  rw [h];ring

theorem skew_mem (F N : ℕ) (k : I → ℤ) (b x : I → ℕ) (z : ℤ)
    (K D : ℝ) (hd : 0 < D) (df : (F:ℝ) < D) (dk : 4*Fintype.card I*K ≤ D)
    (hb : ∀ i, 0 < b i) (hk : ∀ i, |(k i:ℝ)| *b i ≤ K*N)
    (hx : ∀ i, (x i:ℝ) ≤ b i/D) (hz : (N:ℝ)/4 ≤ z ∧ z < N) :
    skew F k x z ∈ rect (sides b (2*N)) := by
  let t := ∑ i, k i * (x i:ℤ)
  have h : |(t:ℝ)| ≤ (N:ℝ)/4 := by
    simp only [t,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    apply (abs_sum_le_sum_abs _ _).trans
    have bd (i : I) : |(k i:ℝ)*x i| ≤ K*N/D := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (x i))]
      apply (mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)).trans
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hk i) hd.le
    apply (sum_le_sum (s:=univ) (fun i _ => bd i)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ hd (by norm_num : (0:ℝ)<4)]
    nlinarith only [mul_le_mul_of_nonneg_right dk (Nat.cast_nonneg (α:=ℝ) N)]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have h1 : t ≤ z := by exact_mod_cast hu.trans hz.1
  have h2 : z-t < (2:ℤ)*N := by
    have he : (z:ℝ) < N := by exact_mod_cast hz.2
    exact_mod_cast (show (z:ℝ)-t < 2*N by linarith [Nat.cast_nonneg (α:=ℝ) N])
  let v : Option I → ℕ := fun i => Option.elim i (z-t).toNat (fun j => F*x j)
  refine (mem_rect _).mpr ⟨v,?_,?_⟩
  · intro i
    cases i with
    | none =>
      change (z-t).toNat < 2*N
      omega
    | some i =>
      have hp : (0:ℝ) < b i := by exact_mod_cast hb i
      have aux := mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg (α:=ℝ) F)
      rw [← mul_div_assoc] at aux
      change F*x i < b i
      exact_mod_cast aux.trans_lt (by rw [div_lt_iff₀ hd];nlinarith : (F:ℝ)*b i / D < b i)
  ext i
  cases i with
  | none =>
    change (((z-t).toNat:ℕ):ℝ) = ((z-t:ℤ):ℝ)
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h1)]
  | some i => rfl
end Sector
