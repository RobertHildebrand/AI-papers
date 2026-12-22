import EEqual
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] [DecidableEq I]

theorem coupled_bounds (j : I) (n : ℕ) (hn : 2 ≤ n)
    {A : ℝ} (ha : Andrews (Fintype.card I + 1) A) :
    let q := fun i => if i = j then n^2 else n
    let R := cap (ordered (some j)) (rect (sides (sides q n) n))
    let P := (equalRoot I n)^Fintype.card I
    P*((n-1:ℕ):ℝ) ≤ lossC (Fintype.card I)*R ∧ (R:ℝ) ≤
      A*(factor (Option I):ℝ)^(Fintype.card I+1)*P*((Fintype.card (Option I):ℝ)+1)*n := by
  intro q R P
  have np : 0 < n := by omega
  let b := fun _ : I => n
  have h : n ≤ q j := by simp [q]; nlinarith
  have ot (i) (ne : i ≠ j) : q i = n := if_neg ne
  have l := (flat_bounds j b n np le_rfl (fun _ _ => rfl) ha).1
  have u := (flat_bounds j q n np h ot ha).2
  have add : (n-1)^2+sides b n (some j) ≤ sides q n (some j) := by
    change (n-1)^2+n ≤ q j
    rw [show q j = n^2 by simp [q]]
    have hh : n-1+1 = n := by omega
    nlinarith
  have sub (i : Option I) (hi : i ≠ some j) : sides b n i ≤ sides q n i := by
    cases i with
    | none => exact le_rfl
    | some i => exact (ot i (fun h => hi (congrArg some h))).ge
  have low := stack (some j) (sides q n) (sides b n) n (n-1) (by omega) add sub
  have high := project_bound (some j) (sides q n) n
  rw [← order_eq] at low high
  have lr := Nat.cast_le (α:=ℝ) |>.mpr low
  have ur := Nat.cast_le (α:=ℝ) |>.mpr high
  rw [Nat.cast_mul] at lr ur
  have lp : 0 ≤ lossC (Fintype.card I) := le_trans (by positivity) (boundC _)
  constructor
  · apply (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left lr lp
  exact ur.trans (mul_le_mul_of_nonneg_right u (by positivity))

omit [Fintype I] [DecidableEq I] in
theorem tall_scale (n : ℕ) (s : Finset I) :
    scale (fun _ : I => n) (n^2) s = (n:ℝ) := by
  have he := scale_pow (fun _ : I => n) (n^2) s
  rw [Nat.cast_pow,prod_const,mul_comm,← pow_add] at he
  have h : 0 ≤ scale (fun _ : I => n) (n^2) s := by unfold scale;positivity
  have ne : s.card+2 ≠ 0 := by omega
  rcases lt_trichotomy (scale (fun _ : I => n) (n^2) s) (n:ℝ) with hl|eq|hg
  · exact False.elim ((pow_lt_pow_left₀ hl h ne).ne he)
  · exact eq
  exact False.elim ((pow_lt_pow_left₀ hg (by positivity) ne).ne he.symm)

theorem independent_bounds (j : I) (n : ℕ) (hn : 0 < n)
    {A : ℝ} (ha : Andrews (Fintype.card I + 1) A) :
    let R := cap (cube (some j)) (rect (sides (fun _ => n) (n^2)))
    (n:ℝ)^Fintype.card I ≤ lossC (Fintype.card I)*R ∧ (R:ℝ) ≤
      A*(factor (Option I):ℝ)^(Fintype.card I+1)*(n:ℝ)^Fintype.card I*((Fintype.card (Option I):ℝ)+1) := by
  intro R
  let b := fun _ : I => n
  have h : n ≤ n^2 := by nlinarith
  obtain ⟨s,_,lo,hi⟩ := cube_bounds j b (n^2) (fun _ => hn) (hn.trans_le h) (fun _ _ => h) ha
  have eq : trim j b (n^2) = b := by ext i;simp [trim,b,min_eq_left h]
  have el : effective b (spans j b) = b := by ext i;simp [effective,spans,b,pad_one hn]
  have ep : price (trim j b (n^2)) (spans j (trim j b (n^2))) (n^2) s = (n:ℝ)^Fintype.card I := by
    rw [eq,price,el,volume]
    unfold b
    rw [tall_scale,prod_const,card_univ,Nat.cast_pow]
    field_simp
  rw [ep] at lo hi
  exact ⟨lo,hi⟩
end Sector
