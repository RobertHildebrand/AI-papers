import GaugeMoment
open MeasureTheory Set Delta
open scoped Topology
noncomputable section
namespace Radial

def coeffG (n j : ℕ) : ℝ := ((j:ℝ)+1)*2^j*(n.choose j:ℝ)
def g (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n+1), coeffG n j / ((n+j).choose j : ℝ)

/-- Differentiate u(1+2u)^n before substituting u=1-r. -/
theorem expansion (n : ℕ) (r : ℝ) (hr : r ≤ 1) :
    profile n r = ∑ j ∈ Finset.range (n+1), coeffG n j * (1-r)^j := by
  let u := 1-r
  let F := fun x : ℝ => x*(2*x+1)^n
  let term := fun (j : ℕ) (x : ℝ) => (2^j*(n.choose j:ℝ))*x^(j+1)
  have eq : F = fun x => ∑ j ∈ Finset.range (n+1), term j x := by
    ext x
    unfold F term
    rw [add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_pow,mul_pow,pow_succ]
    ring
  have h (j : ℕ) (_ : j ∈ Finset.range (n+1)) :
      HasDerivAt (term j) (coeffG n j * u^j) u := by
    unfold term coeffG
    have H := ((hasDerivAt_id' u).pow (j+1)).const_mul ((2:ℝ)^j*(n.choose j:ℝ))
    convert H using 1
    all_goals try rfl
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  have H := HasDerivAt.fun_sum h
  rw [← eq] at H
  have d := (hasDerivAt_id' u).mul ((((hasDerivAt_id' u).const_mul 2).add_const 1).pow n)
  have E := d.unique H
  rw [← E]
  simp only [Pi.pow_apply,one_mul,mul_one]
  have hb : 0 < 3-2*r := by linarith
  unfold profile u
  rw [show 2*(1-r)+1 = 3-2*r by ring]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one,pow_succ]
    field_simp

variable {n : ℕ} {K : Set (V n)}
def clip (K : Set (V n)) (x : V n) := min (gauge K x) 1

theorem radial_integral (hK : IsCompact K) (cv : Convex ℝ K) (h0 : K ∈ 𝓝 0) :
    Integrable (fun x => profile n (clip K x)) (volume.restrict K) ∧
    (∫ x in K, profile n (clip K x)) = volume.real K * g n := by
  let f := fun j (x : V n) => coeffG n j * (1-gauge K x)^j
  have H (j : ℕ) (_ : j ∈ Finset.range (n+1)) : Integrable (f j) (volume.restrict K) :=
    (show Continuous (f j) from continuous_const.mul
      ((continuous_const.sub (continuous_gauge cv h0)).pow _)).continuousOn.integrableOn_compact hK
  have E : (fun x => profile n (clip K x)) =ᵐ[volume.restrict K]
      fun x => ∑ j ∈ Finset.range (n+1), f j x := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hx' := gauge_le_one_of_mem hx
    unfold clip
    rw [min_eq_left hx', expansion _ _ hx']
  refine ⟨(integrable_finsetSum _ H).congr E.symm,?_⟩
  rw [integral_congr_ae E,integral_finsetSum _ H]
  unfold g
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [integral_const_mul,moment hK cv h0]
  ring
#print axioms expansion
#print axioms radial_integral
end Radial
