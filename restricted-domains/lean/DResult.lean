import DLow
import DPad
import DClip
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

def trim (j : I) (b : I → ℕ) (N : ℕ) (i : I) :=
  if i = j then min (b j) N else b i

theorem cube_bounds (j : I) (q : I → ℕ) (N : ℕ) (hq : ∀ i, 0 < q i)
    (hn : 0 < N) (hm : ∀ i, i ≠ j → q i ≤ N)
    {A : ℝ} (ha : Andrews (Fintype.card I + 1) A) :
    let b := trim j q N
    let l := spans j b
    let R := cap (cube (some j)) (rect (sides q N))
    ∃ s, (∀ t, price b l N s ≤ price b l N t) ∧
      price b l N s ≤ lossC (Fintype.card I) * R ∧
      (R:ℝ) ≤ A * (factor (Option I):ℝ)^(Fintype.card I + 1) *
        price b l N s * ((Fintype.card (Option I):ℝ)+1) := by
  intro b l R
  let r := cap (cube (some j)) (rect (sides b N))
  have hb (i) : 0 < b i := by
    by_cases he : i = j
    · simpa [b,trim,he] using (show 0 < min (q j) N from lt_min (hq j) hn)
    simpa [b,trim,he] using hq i
  have le (i) : b i ≤ N := by
    by_cases he : i = j
    · simp [b,trim,he]
    simpa [b,trim,he] using hm i he
  have lr : r ≤ R := by
    apply cap_mono
    intro x hx
    obtain ⟨u,hu,rfl⟩ := (mem_rect _).mp hx
    refine (mem_rect _).mpr ⟨u,?_,rfl⟩
    intro i
    apply (hu i).trans_le
    cases i with
    | none => exact le_rfl
    | some i => by_cases he : i = j <;> simp [sides,b,trim,he]
  have ur : R ≤ r * (Fintype.card (Option I)+1) := by
    by_cases he : N ≤ q j
    · apply clip (some j) (sides q N) (sides b N) N hn
      · simp [sides,b,trim,min_eq_right he]
      intro i hi
      cases i with
      | none => simp [sides]
      | some i =>
        have h : i ≠ j := fun e => hi (congrArg some e)
        simp [sides,b,trim,h,hm i h]
    have heq : b = q := by
      funext i
      by_cases h : i = j <;> simp [b,trim,h,min_eq_left (le_of_not_ge he)]
    have er : r = R := by unfold r R;rw [heq]
    rw [er,mul_add,mul_one]
    exact Nat.le_add_left _ _
  obtain ⟨hc,hl,hmax,sq⟩ := span_facts j b N hb le
  have hp (i) : 0 < effective b l i := (hb i).trans_le (hl i)
  obtain ⟨s,ht,mx⟩ := choose_cut _ _ hp hn
  refine ⟨s,?_,?_,?_⟩
  · intro t
    have hi : 0 < ∏ i ∈ t, (effective b l i:ℝ) :=
      prod_pos (fun i _ => by exact_mod_cast hp i)
    have hpos : 0 < scale (effective b l) N t := Real.rpow_pos_of_pos (mul_pos (by positivity) hi) _
    exact div_le_div_of_nonneg_left (by unfold volume;positivity : 0 ≤ volume b N)
      (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le (mx t) 2)
  · have lo := thin_lower j b l N hb hl hmax sq s ht mx
    have he : 0 ≤ lossC (Fintype.card I) := le_trans (by positivity) (boundC _)
    exact lo.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lr) he)
  · have hi := thick_upper j b l N hb hn hc ha s
    have ub : (R:ℝ) ≤ (r:ℝ) * ((Fintype.card (Option I):ℝ)+1) := by exact_mod_cast ur
    exact ub.trans (mul_le_mul_of_nonneg_right hi (by positivity))
end Sector
