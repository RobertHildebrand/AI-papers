import Multipliers
import GroupOpt
namespace JointCuts
set_option maxHeartbeats 1400000

theorem ramp_unit (n r t : ℕ) (hn : 0 < n) (ht : t < n+r+1) :
    0 ≤ rampAt n r t ∧ rampAt n r t ≤ 1 := by
  unfold rampAt
  split
  · exact ⟨by positivity, (div_le_one (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast ‹t ≤ n›)⟩
  · refine ⟨by positivity,(div_le_one (by positivity : 0 < (r:ℝ)+1)).mpr ?_⟩
    exact_mod_cast (show n+r+1-t ≤ r+1 by omega)

theorem ramp_sum (n r x y z : ℕ) (hn : 0 < n) (hx : x < n+r+1)
    (hy : y < n+r+1) (hz : z < n+r+1)
    (hs : x+y = z ∨ x+y = z+(n+r+1)) :
    rampAt n r z ≤ rampAt n r x + rampAt n r y := by
  have upper := (ramp_unit n r z hn hz).2
  have mixed (u v : ℕ) (hu : u ≤ n) (hv : n < v) (hv' : v < n+r+1)
      (h : u+v = z ∨ u+v = z+(n+r+1)) :
      rampAt n r z ≤ rampAt n r u + rampAt n r v := by
    rcases h with h|h
    · apply le_add_of_nonneg_of_le (ramp_unit n r u hn (by omega)).1
      rw [rampAt,ite_eq_right (by omega : ¬z ≤ n),rampAt,ite_eq_right (not_le.mpr hv)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show n+r+1-z ≤ n+r+1-v by omega))
        (by positivity)
    · apply le_add_of_le_of_nonneg _ (ramp_unit n r v hn hv').1
      rw [rampAt,ite_eq_left (by omega : z ≤ n),rampAt,ite_eq_left hu]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show z ≤ u by omega)) (by positivity)
  by_cases a : x ≤ n
  · by_cases b : y ≤ n
    · rw [show rampAt n r x = _ from ite_eq_left a,show rampAt n r y = _ from ite_eq_left b,
        ← add_div, ← Nat.cast_add]
      by_cases h : x+y ≤ n
      · rw [rampAt,ite_eq_left (by omega : z ≤ n),show z = x+y by omega]
      exact upper.trans ((one_le_div (by positivity : 0 < (n:ℝ))).mpr
        (by exact_mod_cast (show n ≤ x+y by omega)))
    exact mixed x y a (by omega) hy hs
  by_cases b : y ≤ n
  · rw [add_comm]
    exact mixed y x b (by omega) hx (by omega)
  rw [show rampAt n r x = _ from ite_eq_right a,show rampAt n r y = _ from ite_eq_right b,
    ← add_div, ← Nat.cast_add]
  by_cases h : n < z
  · rw [rampAt,ite_eq_right (not_le.mpr h)]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (show n+r+1-z ≤ n+r+1-x+(n+r+1-y) by omega)) (by positivity)
  exact upper.trans ((one_le_div (by positivity : 0 < (r:ℝ)+1)).mpr
    (by exact_mod_cast (show r+1 ≤ n+r+1-x+(n+r+1-y) by omega)))

theorem ramp_symm (n r x y : ℕ) (hn : 0 < n) (hx : x < n+r+1)
    (hy : y < n+r+1) (hs : x+y = n ∨ x+y = n+(n+r+1)) :
    rampAt n r x + rampAt n r y = 1 := by
  unfold rampAt
  rcases hs with h|h
  · rw [ite_eq_left (by omega : x ≤ n),ite_eq_left (by omega : y ≤ n),
      ← add_div, ← Nat.cast_add,h,div_self (by positivity)]
  · rw [ite_eq_right (by omega : ¬ x ≤ n),ite_eq_right (by omega : ¬ y ≤ n),
      ← add_div, ← Nat.cast_add,show n+r+1-x+(n+r+1-y) = r+1 by omega,
      Nat.cast_add,Nat.cast_one,div_self (by positivity)]

theorem multiplier_feasible (n r : ℕ) (hn : 0 < n) :
    multiplierCut n r ∈ groupCuts (↑(n+r : ℕ) : ZMod (n+r+1)) := by
  let k : ZMod (n+r+1) := ↑(r+1 : ℕ)
  have sum (u v : ZMod (n+r+1)) :
      u.val+v.val = (u+v).val ∨ u.val+v.val = (u+v).val+(n+r+1) := by
    rcases lt_or_ge (u.val+v.val) (n+r+1) with h|h
    · exact Or.inl (ZMod.val_add_of_lt h).symm
    · exact Or.inr (ZMod.val_add_val_of_le h)
  have kb : k * (↑(n+r : ℕ) : ZMod (n+r+1)) = ↑n := by
    have h : (↑(n+r : ℕ) : ZMod (n+r+1)) + 1 = 0 := by
      rw [← Nat.cast_add_one,ZMod.natCast_self]
    have e := eq_neg_of_add_eq_zero_left h
    rw [e,mul_neg,mul_one]
    apply neg_eq_of_add_eq_zero_left
    unfold k
    rw [← Nat.cast_add,show n+(r+1) = n+r+1 by omega,ZMod.natCast_self]
  refine ⟨fun x => rampAt n r (k*x).val,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,rfl⟩
  · simp [rampAt]
  · exact fun x => (ramp_unit n r _ hn (k*x).val_lt).1
  · intro x y
    simp only [mul_add]
    exact ramp_sum n r _ _ _ hn (k*x).val_lt (k*y).val_lt (ZMod.val_lt _) (sum _ _)
  · intro x
    apply ramp_symm n r _ _ hn (ZMod.val_lt _) (ZMod.val_lt _)
    have a := sum (k*x) (k*((↑(n+r : ℕ) : ZMod (n+r+1))-x))
    rw [← mul_add,add_sub_cancel,kb,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)] at a
    exact a
end JointCuts
