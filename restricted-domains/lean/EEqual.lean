import EOrder
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] [DecidableEq I]

def equalRoot (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :=
  scale (fun _ : I => n) n univ

omit [DecidableEq I] [Fintype I] in
theorem root_identity (n : ℕ) (s : Finset I) :
    scale (fun _ : I => n) n s ^ (s.card+2) = (n:ℝ)^(s.card+1) := by
  rw [scale_pow,prod_const,pow_succ']

theorem equal_price (n : ℕ) (hn : 0 < n) :
    let q := fun _ : I => n
    let l := fun _ : I => 1
    let T := equalRoot I n
    price q l n univ = T^Fintype.card I ∧
      ∀ s, price q l n univ ≤ price q l n s := by
  intro q l T
  have eq : effective q l = q := by ext; simp [effective,l]
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pt (s : Finset I) : 0 < scale q n s := by unfold scale q;rw [prod_const];positivity
  have tp : 0 < T := pt _
  have he : T^(Fintype.card I+2) = (n:ℝ)^(Fintype.card I+1) := by
    simpa [T,equalRoot] using (root_identity n (univ : Finset I))
  have tn : T ≤ n := by
    by_contra! h
    have hl := pow_lt_pow_left₀ h (by positivity) (show Fintype.card I+2 ≠ 0 by omega)
    rw [he] at hl
    exact hl.not_ge (pow_le_pow_right₀ np (by omega))
  have mx (s : Finset I) : scale q n s ≤ T := by
    let k := Fintype.card I - s.card
    have co : s.card ≤ Fintype.card I := card_le_univ _
    have he1 : s.card+1+k = Fintype.card I+1 := by unfold k;omega
    have he2 : s.card+2+k = Fintype.card I+2 := by unfold k;omega
    by_contra! h
    have lt := pow_lt_pow_left₀ h tp.le (show s.card+2 ≠ 0 by omega)
    have e := mul_lt_mul_of_pos_right lt (pow_pos tp k)
    rw [← pow_add,he2,he] at e
    have ec : scale q n s ^ (s.card+2) = (n:ℝ)^(s.card+1) := root_identity n s
    rw [ec] at e
    apply e.not_ge
    rw [← he1,pow_add _ (s.card+1) k]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le tn _) (by positivity)
  constructor
  · unfold price volume
    rw [eq];unfold q;rw [prod_const,card_univ]
    change (n:ℝ)*(n:ℝ)^Fintype.card I/T^2 = T^Fintype.card I
    rw [div_eq_iff (by positivity : T^2 ≠ 0),← pow_add,he,pow_succ']
  intro s
  unfold price
  rw [eq]
  exact div_le_div_of_nonneg_left (by unfold volume;positivity) (pow_pos (pt s) _)
    (pow_le_pow_left₀ (pt s).le (mx s) _)

theorem flat_bounds (j : I) (q : I → ℕ) (n : ℕ) (hn : 0 < n)
    (h : n ≤ q j) (ot : ∀ i, i ≠ j → q i = n)
    {A : ℝ} (ha : Andrews (Fintype.card I + 1) A) :
    let R := cap (cube (some j)) (rect (sides q n))
    let P := (equalRoot I n)^Fintype.card I
    P ≤ lossC (Fintype.card I)*R ∧ (R:ℝ) ≤
      A*(factor (Option I):ℝ)^(Fintype.card I+1)*P*((Fintype.card (Option I):ℝ)+1) := by
  intro R P
  have pos (i) : 0 < q i := by
    by_cases hi : i = j
    · subst i;exact hn.trans_le h
    rw [ot i hi];exact hn
  obtain ⟨s,mn,lo,hi⟩ := cube_bounds j q n pos hn (fun i he => (ot i he).le) ha
  have eq : trim j q n = fun _ => n := by
    ext i
    by_cases e : i = j
    · simp [trim,e,min_eq_right h]
    simp [trim,e,ot i e]
  have el : spans j (fun _ => n) = fun _ => 1 := by ext;exact pad_one hn
  rw [eq,el] at mn lo hi
  obtain ⟨e,w⟩ := equal_price (I:=I) n hn
  have yes := (mn univ).antisymm (w s)
  rw [yes,e] at lo hi
  exact ⟨lo,hi⟩
end Sector
