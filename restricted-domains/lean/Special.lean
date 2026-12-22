import Solver
open Finset
noncomputable section
namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem elongated {q : I → ℕ} {H : ℕ} (hh : 1 ≤ H)
    (hq : ∀ i, q i ^ 2 ≤ H) (s : Finset I) (hs : ∀ t, scale q H t ≤ scale q H s) :
    scale q H s ^ 2 = H := by
  have hm (i) : q i ≤ H := by nlinarith [hq i]
  apply le_antisymm _ (scale_bounds hh q hm s hs).1
  by_contra! h
  have e := pow_lt_pow_left₀ h (by positivity) (show s.card + 2 ≠ 0 by omega)
  rw [pow_right_comm,scale_pow,mul_pow,← prod_pow] at e
  have g : ∏ i ∈ s, (q i:ℝ)^2 ≤ (H:ℝ)^s.card := by
    simpa using prod_le_prod (s:=s) (f:=fun i => (q i:ℝ)^2) (g:=fun _ => (H:ℝ))
      (fun _ _ => by positivity) (fun i _ => by
        change (q i:ℝ)^2 ≤ (H:ℝ)
        exact_mod_cast hq i)
  rw [pow_add,mul_comm ((H:ℝ)^s.card)] at e
  exact e.not_ge (mul_le_mul_of_nonneg_left g (by positivity))

theorem balanced {H : ℕ} (hh : 1 ≤ H) (s : Finset I)
    (hs : ∀ t : Finset I, scale (fun _ => H) H t ≤ scale (fun _ : I => H) H s) :
    let d := (Fintype.card I:ℝ)+1
    scale (fun _ => H) H s ^ 2 = (H:ℝ) ^ (2*d/(d+1)) ∧
    cost (fun _ => H) H s = (H:ℝ) ^ (d*(d-1)/(d+1)) := by
  intro d
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hh
  have hv : volume (fun _ : I => H) H = (H:ℝ)^d := by
    rw [volume,prod_const,card_univ]
    unfold d
    rw [Real.rpow_add_one hp.ne',Real.rpow_natCast,mul_comm]
  have e : scale (fun _ => H) H s ^ 2 = (H:ℝ) ^ (2*d/(d+1)) := by
    have le := (cut_gains hh (q:=fun _ => H) (fun _ => hh) (fun _ => le_rfl) s).1
    have ge := pow_le_pow_left₀ (show 0 ≤ scale (fun _ : I => H) H univ by unfold scale; positivity)
      (hs univ) 2
    rw [scale_gain,card_univ] at ge
    change gainPow (volume (fun _ : I => H) H) d ≤ _ at ge
    rw [hv,attain (by exact_mod_cast hh) (by unfold d; simp)] at ge
    push_cast at le
    rw [le_antisymm le ge]
    change (H:ℝ)*(H:ℝ)^expo d = _
    rw [mul_comm,← Real.rpow_add_one hp.ne',expo]
    congr 1
    have hd : 0 < d := by unfold d; positivity
    field_simp
    ring
  refine ⟨e,?_⟩
  rw [cost,hv,e,← Real.rpow_sub hp]
  congr 1
  have hd : 0 < d := by unfold d; positivity
  field_simp
  ring
end Grid

#check @Grid.elongated
#print axioms Grid.elongated
#check @Grid.balanced
#print axioms Grid.balanced
