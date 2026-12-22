import DUpper
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

def padlen (H q : ℕ) := max 1 ⌊Real.sqrt ((H:ℝ)/q)⌋₊
theorem pad_facts {H q : ℕ} (hq : 0 < q) :
    1 ≤ padlen H q ∧ (1 < padlen H q → q * padlen H q ^ 2 ≤ H) ∧
      H*q ≤ 4*(q*padlen H q)^2 := by
  let r := Real.sqrt ((H:ℝ)/q)
  have h : r^2 = (H:ℝ)/q := Real.sq_sqrt (by positivity)
  have p : 0 < (q:ℝ) := by exact_mod_cast hq
  have lo : 1 ≤ padlen H q := le_max_left _ _
  refine ⟨lo,?_,?_⟩
  · intro he
    have e : padlen H q = ⌊r⌋₊ := max_eq_right (by unfold padlen at he; omega)
    have he' : (padlen H q:ℝ) ≤ r := by rw [e];exact Nat.floor_le (Real.sqrt_nonneg _)
    have hu := pow_le_pow_left₀ (by positivity : 0 ≤ (padlen H q:ℝ)) he' 2
    rw [h,le_div_iff₀ p,mul_comm] at hu
    exact_mod_cast hu
  · have m : ⌊r⌋₊ ≤ padlen H q := le_max_right _ _
    have m' : (⌊r⌋₊:ℝ) ≤ (padlen H q:ℝ) := by exact_mod_cast m
    have lo' : (1:ℝ) ≤ (padlen H q:ℝ) := by exact_mod_cast lo
    have hu : r ≤ 2*(padlen H q:ℝ) := by linarith [Nat.lt_floor_add_one r]
    have aux := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
    rw [h,div_le_iff₀ p] at aux
    have hx : (H:ℝ)*q ≤ 4*((q:ℝ)*padlen H q)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right aux p.le]
    exact_mod_cast hx

theorem pad_one {H : ℕ} (hh : 0 < H) : padlen H H = 1 := by
  have hn : (H:ℝ) ≠ 0 := by positivity
  simp [padlen,div_self hn]

def spans (j : I) (b : I → ℕ) (i : I) := padlen (b j) (b i)
omit [DecidableEq I] [Fintype I] in
theorem span_facts (j : I) (b : I → ℕ) (N : ℕ)
    (hb : ∀ i, 0 < b i) (le : ∀ i, b i ≤ N) :
    copies (sides b N) (sides (spans j b) 1) (some j) ∧
    (∀ i, b i ≤ b i*spans j b i) ∧ (∀ i, b i*spans j b i ≤ N) ∧
    (∀ i, b j*b i ≤ 4*(b i*spans j b i)^2) := by
  have fact := fun i => pad_facts (H:=b j) (hb i)
  refine ⟨⟨pad_one (hb j),?_,?_⟩,?_,?_,fun i => (fact i).2.2⟩
  · intro i;cases i with
    | none => exact Nat.zero_lt_one
    | some i => exact (fact i).1
  · intro i;cases i with
    | none => simp [sides]
    | some i => exact (fact i).2.1
  · intro i
    exact Nat.le_mul_of_pos_right _ (fact i).1
  intro i
  by_cases h : 1 < spans j b i
  · have h1 : spans j b i ≤ spans j b i ^ 2 := by nlinarith
    exact (Nat.mul_le_mul_left _ h1).trans (((fact i).2.1 h).trans (le j))
  have he : spans j b i = 1 := le_antisymm (by omega) (fact i).1
  rw [he,mul_one]
  exact le i
end Sector
