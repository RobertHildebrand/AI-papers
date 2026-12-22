import DLP
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

def meanW (H q : ℕ) := Real.sqrt ((q:ℝ)*max (q:ℝ) H)

theorem real_pad (H q : ℕ) (hq : 0 < q) :
    let Q := ((q*padlen H q:ℕ):ℝ)
    Q ≤ meanW H q ∧ meanW H q ≤ 2*Q := by
  intro Q
  obtain ⟨hl,hcost,hs⟩ := pad_facts (H:=H) hq
  have he : (meanW H q)^2 = (q:ℝ)*max (q:ℝ) H := Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ meanW H q := Real.sqrt_nonneg _
  have h1 : (q:ℝ) ≤ Q := by unfold Q;exact_mod_cast (Nat.le_mul_of_pos_right q hl)
  have h2 : 0 ≤ Q := Nat.cast_nonneg _
  have h3 : (H:ℝ)*q ≤ 4*Q^2 := by unfold Q;exact_mod_cast hs
  constructor
  · have hb : Q^2 ≤ (q:ℝ)*max (q:ℝ) H := by
      by_cases e : 1 < padlen H q
      · have a : Q^2 ≤ (q:ℝ)*H := by
          have aux := Nat.mul_le_mul_left q (hcost e)
          have he' : (q * padlen H q)^2 ≤ q * H := by nlinarith
          unfold Q;exact_mod_cast he'
        exact a.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
      have eq : Q = (q:ℝ) := by simp [Q,show padlen H q = 1 by omega]
      rw [eq,sq]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
    nlinarith
  rcases le_total (q:ℝ) H with h|h
  · rw [max_eq_right h] at he;nlinarith
  rw [max_eq_left h] at he
  nlinarith [Nat.cast_nonneg (α:=ℝ) q]

omit [Fintype I] [DecidableEq I] in
theorem compare_root (Q : I → ℕ) (N : ℕ) (s : Finset I) (u : I → ℝ)
    (h : ∀ i, (Q i:ℝ) ≤ u i ∧ u i ≤ 2*Q i)
    (v : ℝ) (hv : 0 ≤ v) (he : v^(s.card+2) = N * ∏ i ∈ s, u i) :
    scale Q N s ≤ v ∧ v ≤ 2 * scale Q N s := by
  have hp : 0 ≤ scale Q N s := by unfold scale;positivity
  have hu (i) := (Nat.cast_nonneg (α:=ℝ) (Q i)).trans (h i).1
  constructor
  · by_contra! lt
    have a := pow_lt_pow_left₀ lt hv (show s.card+2 ≠ 0 by omega)
    rw [scale_pow,he] at a
    exact a.not_ge (mul_le_mul_of_nonneg_left
      (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => (h i).1)) (by positivity))
  by_contra! lt
  have a := pow_lt_pow_left₀ lt (by positivity) (show s.card+2 ≠ 0 by omega)
  rw [mul_pow,scale_pow,he] at a
  have b := prod_le_prod (s:=s) (fun i _ => hu i) (fun i _ => (h i).2)
  rw [prod_mul_distrib,prod_const] at b
  apply a.not_ge
  apply (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans
  rw [← mul_assoc,mul_comm (N:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
end Sector
