import Gap
import FixedLimit

open MeasureTheory
namespace JointCuts
noncomputable section

/-- Multiplication by a nonzero residue permutes the nonzero axes. -/
theorem axis_permutation {d : ℕ} [Fact (d+1).Prime] (k : ZMod (d+1)) (hk : k ≠ 0) :
    ∃ σ : Equiv.Perm (Fin d), ∀ i, (σ i).val+1 = (k * residue i).val := by
  have h (i : Fin d) : ∃ j : Fin d, j.val+1 = (k * residue i).val := by
    have hn := mt (ZMod.val_eq_zero _).mp (mul_ne_zero hk (residue_ne i))
    have ht := (k * residue i).val_lt
    exact ⟨⟨(k * residue i).val-1, by omega⟩, by simp; omega⟩
  choose f hf using h
  have inj : Function.Injective f := by
    intro i j he
    have eq : (k * residue i).val = (k * residue j).val := by rw [← hf, ← hf, he]
    have h' := congrArg (fun m : ℕ => (m : ZMod (d+1))) eq
    simp only [ZMod.natCast_zmod_val] at h'
    have t := congrArg ZMod.val (mul_left_cancel₀ hk h')
    simp only [residue, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt),
      Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)] at t
    exact Fin.ext (by omega)
  exact ⟨Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩, hf⟩

/-- The two pieces in residue order, with q=n+r+1 and k=r+1. -/
def rampAt (n r t : ℕ) : ℝ :=
  if t ≤ n then (t : ℝ)/n else ((n+r+1-t : ℕ) : ℝ)/((r : ℝ)+1)

def multiplierCut (n r : ℕ) (i : Fin (n+r)) : ℝ :=
  rampAt n r (((↑(r+1 : ℕ) : ZMod (n+r+1)) * residue i).val)

theorem multiplier_product (n r : ℕ) (hn : 0 < n) [Fact (n+r+1).Prime] :
    (∀ i, 0 < multiplierCut n r i) ∧
    (∏ i, multiplierCut n r i) = twoRampProduct n r := by
  have hk : (↑(r+1 : ℕ) : ZMod (n+r+1)) ≠ 0 := by
    intro h
    have t := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at t
    omega
  obtain ⟨σ, hσ⟩ := axis_permutation _ hk
  have he (i) : multiplierCut n r i = rampAt n r ((σ i).val+1) := by
    unfold multiplierCut; rw [hσ]
  constructor
  · intro i
    rw [he, rampAt]
    have := (σ i).isLt
    split
    · positivity
    · have : 0 < n+r+1-((σ i).val+1) := by omega
      positivity
  simp_rw [he]
  rw [Equiv.prod_comp σ (fun i => rampAt n r (i.val+1)),
    Fin.prod_univ_eq_prod_range (fun i => rampAt n r (i+1)), Finset.prod_range_add]
  unfold twoRampProduct rampProduct
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [rampAt, ite_eq_left (show i+1 ≤ n from Finset.mem_range.mp hi)]
  · rw [← Finset.prod_range_reflect (fun j => ((j+1 : ℕ) : ℝ)/((r : ℝ)+1)) r]
    apply Finset.prod_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [rampAt, ite_eq_right (by omega : ¬n+j+1 ≤ n),
      show n+r+1-(n+j+1) = r-1-j+1 by omega]

theorem multiplier_volume (n r : ℕ) (hn : 0 < n) [Fact (n+r+1).Prime] :
    volume.real (cutRegion (multiplierCut n r)) /
      volume.real (cutRegion (fun i : Fin (n+r) => ((i.val+1 : ℕ) : ℝ)/(n+r : ℝ))) =
      ((n+r).factorial : ℝ)/((n : ℝ)+r)^(n+r) *
      ((n : ℝ)^n/n.factorial) * (((r : ℝ)+1)^r/r.factorial) := by
  obtain ⟨hp,he⟩ := multiplier_product n r hn
  apply two_ramp_volume_ratio n r hn _ _ hp (fun i => by positivity) he
  exact Fin.prod_univ_eq_prod_range (fun j => ((j+1 : ℕ) : ℝ)/(n+r : ℝ)) (n+r)

open Filter
open scoped Topology

/-- Along every unbounded sequence tending to infinity with prime q=n+r+1. -/
theorem multiplier_volume_limit (r : ℕ) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hp : ∀ m, (n m+r+1).Prime) :
    Tendsto (fun m => volume.real (cutRegion (multiplierCut (n m) r)) /
      volume.real (cutRegion (fun i : Fin (n m+r) => ((i.val+1 : ℕ) : ℝ)/(n m+r : ℝ))))
      atTop (𝓝 ((((r : ℝ)+1)^r/r.factorial)*Real.exp (-(r : ℝ)))) := by
  apply ((fixed_product_ratio_limit r).comp hn).congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with m hm
  letI : Fact (n m+r+1).Prime := ⟨hp m⟩
  rw [multiplier_volume _ _ hm]
  exact multiplicative_product_ratio (n m) r hm

end
end JointCuts
