import Lower
import Transfer
open Finset
noncomputable section
namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]

def scale (q : I → ℕ) (H : ℕ) (s : Finset I) :=
  ((H:ℝ) * ∏ i ∈ s, (q i:ℝ)) ^ (((s.card+2 : ℕ):ℝ)⁻¹)
def volume (q : I → ℕ) (H : ℕ) := (H:ℝ) * ∏ i, (q i:ℝ)
def cost (q : I → ℕ) (H : ℕ) (s : Finset I) :=
  volume q H / (scale q H s)^2

omit [Fintype I] [DecidableEq I] in
theorem scale_pow (q : I → ℕ) (H : ℕ) (s : Finset I) :
    scale q H s ^ (s.card+2) = H * ∏ i ∈ s, (q i:ℝ) := by
  unfold scale
  exact Real.rpow_inv_natCast_pow (by positivity) (by omega)

/-- The box lower bound, for arbitrary positive horizontal side counts
bounded by H, without a supplied scale or any probabilistic hypotheses. -/
theorem sharp_lower (q : I → ℕ) {H : ℕ} (hH : 1 ≤ H) (hq : ∀ i, 0 < q i)
    (hmax : ∀ i, q i ≤ H) :
    ∃ (s : Finset I) (n : I → ℕ) (z : Pts n → ℤ) (G : Finset (Pts n)) (a w : I → ℝ),
      (∀ t, cost q H s ≤ cost q H t) ∧
      (∀ i, n i ≤ q i) ∧ (∀ x, 0 ≤ z x ∧ z x < H) ∧
      cost q H s ≤ 4 * (8*((Fintype.card I:ℝ)+1))^(Fintype.card I+1) *
        3^Fintype.card I * G.card ∧
      ∀ x ∈ G, ∀ y, x ≠ y →
        score a w (fun i => (x i).val) (fun i => (y i).val) (z y) <
        score a w (fun i => (x i).val) (fun i => (x i).val) (z x) := by
  obtain ⟨s,_,hs⟩ := exists_max_image univ (scale q H) univ_nonempty
  have hh : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have ht (t : Finset I) : 0 < scale q H t := by
    have hp : 0 < ∏ i ∈ t, (q i:ℝ) := prod_pos fun i _ => by exact_mod_cast hq i
    exact Real.rpow_pos_of_pos (mul_pos hh hp) _
  have all (t : Finset I) : (H:ℝ) * (∏ i ∈ t, (q i:ℝ)) ≤ scale q H s ^ (t.card+2) := by
    rw [← scale_pow]
    exact pow_le_pow_left₀ (ht t).le (hs t (mem_univ _)) _
  by_cases large : 8 ≤ H
  case neg =>
    let n : I → ℕ := fun _ => 1
    let x : Pts n := fun _ => ⟨0,by simp [n]⟩
    refine ⟨s,n,fun _ => 0,{x},fun _ => 0,fun _ => 0,?_,hq,?_,?_,?_⟩
    · intro t
      exact div_le_div_of_nonneg_left (by unfold volume; positivity)
        (pow_pos (ht t) _) (pow_le_pow_left₀ (ht t).le (hs t (mem_univ _)) _)
    · intro y; exact ⟨le_rfl,by change (0:ℤ) < H; omega⟩
    · rw [card_singleton,Nat.cast_one,mul_one]
      have hs1 : 1 ≤ scale q H s ^ 2 := by
        have h0 := all ∅
        simp only [prod_empty, mul_one,card_empty,zero_add] at h0
        exact (show (1:ℝ) ≤ H by exact_mod_cast hH).trans h0
      have ub : volume q H ≤ 8^(Fintype.card I + 1) := by
        rw [pow_succ', volume]
        have h8 : (H:ℝ) ≤ 8 := by exact_mod_cast (show H ≤ 8 by omega)
        apply mul_le_mul h8 _ (by positivity) (by norm_num)
        simpa using (prod_le_prod (s:=univ) (f:=fun i => (q i:ℝ)) (g:=fun _ => (8:ℝ))
          (fun _ _ => by positivity) (fun i _ => (Nat.cast_le.mpr (hmax i)).trans h8))
      have hn : 0 ≤ (Fintype.card I:ℝ) := by positivity
      have h3 : (1:ℝ) ≤ 3^Fintype.card I := one_le_pow₀ (by norm_num)
      have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8)
        (show (8:ℝ) ≤ 8*((Fintype.card I:ℝ)+1) by linarith) (Fintype.card I+1)
      refine (div_le_self (by unfold volume; positivity) hs1).trans (ub.trans (hb.trans ?_))
      exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans
        (le_mul_of_one_le_right (by positivity) h3)
    · intro y _ z h
      exact (h (funext fun i => Subsingleton.elim (α := Fin 1) (y i) (z i))).elim
  obtain ⟨n,z,G,a,w,hn,hz,hc,he⟩ :=
    lower q large hq hmax _ (ht s) all ⟨s,(scale_pow q H s).symm⟩ _ rfl
  refine ⟨s,n,z,G,a,w,?_,hn,hz,hc,he⟩
  intro t
  exact div_le_div_of_nonneg_left (by unfold volume; positivity)
    (pow_pos (ht t) _) (pow_le_pow_left₀ (ht t).le (hs t (mem_univ _)) _)

omit [DecidableEq I] in
/-- A layer bound for one cut implies the corresponding scale estimate.
The analytic vertex estimate in each layer is supplied explicitly. -/
theorem cut_upper {X Y : Type} [Fintype Y] [DecidableEq Y] (q : I → ℕ) (H : ℕ)
    (s : Finset I) (A : Finset X) (layer : X → Y) (C : ℝ)
    (labels : (Fintype.card Y:ℝ) * ((H:ℝ) * ∏ i ∈ s, (q i:ℝ)) = volume q H)
    (localBound : ∀ y, ((A.filter fun x => layer x = y).card : ℝ) ≤
      C * ((H:ℝ) * ∏ i ∈ s, (q i:ℝ)) / scale q H s ^ 2) :
    (A.card:ℝ) ≤ C * cost q H s := by
  apply (slice A layer _ localBound).trans
  unfold cost
  rw [← labels]
  exact le_of_eq (by ring)

/-- Equality of projected representatives implies equality at every query. -/
theorem projected_injection {R V T Y : Type} (rep : R → V) (atPt : R → T)
    (proj : V → Y) (value : Y → T → ℝ) (face : R → Set V)
    (separate : Function.Injective face)
    (tie : ∀ r v, v ∈ face r → ∀ t, value (proj v) t = value (proj (rep r)) t)
    (exactFace : ∀ r v, v ∈ face r ↔
      value (proj v) (atPt r) = value (proj (rep r)) (atPt r)) :
    Function.Injective (fun r => proj (rep r)) := by
  intro r s eq
  change proj (rep r) = proj (rep s) at eq
  apply separate
  ext v
  constructor
  · intro h; rw [exactFace, tie r v h,eq]
  · intro h; rw [exactFace, tie s v h,eq]
end Grid
