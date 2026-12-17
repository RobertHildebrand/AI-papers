import Objective
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Gauge
open MeasureTheory Set
noncomputable section
namespace Radial

def beta (n j : ℕ) := ∫ x in (0:ℝ)..1, x^n*(1-x)^j

theorem recursion (n j : ℕ) :
    ((n:ℝ)+j+2)*beta n (j+1) = (j+1:ℝ)*beta n j := by
  let f := fun x : ℝ => x^(n+1)*(1-x)^(j+1)
  let g := fun x : ℝ => ((n:ℝ)+j+2)*(x^n*(1-x)^(j+1)) - (j+1:ℝ)*(x^n*(1-x)^j)
  have der (x : ℝ) : HasDerivAt f (g x) x := by
    have h := ((hasDerivAt_id' x).pow (n+1)).mul
      (((hasDerivAt_id' x).const_sub (1:ℝ)).pow (j+1))
    unfold f g
    convert h using 1
    all_goals try rfl
    simp only [Pi.pow_apply,Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := g)
    (a := 0) (b := 1) (fun x _ => der x) ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)
  unfold g at H
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at H
  · simpa [beta,f,sub_eq_zero] using H
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem beta_exact (n j : ℕ) :
    (j+1:ℝ)*beta n j = 1 / ((n+j+1).choose (j+1) : ℝ) := by
  have cast (k : ℕ) : ((n+k+1).choose (k+1) : ℝ) =
      ((n+k+1).factorial : ℝ) / ((k+1).factorial * (n.factorial:ℝ)) := by
    rw [Nat.cast_choose ℝ (by omega), show n+k+1-(k+1) = n by omega]
  induction j with
  | zero =>
    simp [beta, integral_pow]
  | succ j ih =>
    rw [cast j] at ih
    rw [cast (j+1), show n+(j+1)+1 = n+j+1+1 by omega]
    have h := recursion n j
    have e : beta n (j+1) = ((j:ℝ)+1)*beta n j / ((n:ℝ)+j+2) :=
      (eq_div_iff (by positivity)).mpr (by linarith)
    rw [e,ih,Nat.factorial_succ (n+j+1),Nat.factorial_succ (j+1)]
    push_cast
    field_simp
    ring
#print axioms recursion
#print axioms beta_exact
end Radial
