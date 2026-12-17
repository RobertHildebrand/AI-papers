import RealShop
noncomputable section
open Finset ContinuousLot
namespace FloorReal
variable (m : ℕ) (p t : ℝ)
def G (y : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Ico (n-m) n, if _h : i < n then
    (⌊(y + G y i + i*t)/p⌋₊ : ℝ) else 0
termination_by n

def w (y : ℝ) (i : ℕ) := (y + G m p t y i + i*t)/p
def C (y : ℝ) (i : ℕ) : ℝ := ⌊w m p t y i⌋₊

theorem eq (y : ℝ) (n : ℕ) : G m p t y n = roll m (C m p t y) n := by
  rw [G]
  apply sum_congr rfl
  intro i hi
  rw [dite_eq_left (mem_Ico.mp hi).2]
  rfl

theorem zero (y : ℝ) : G m p t y 0 = 0 := by rw [eq]; simp [roll]

theorem step (y : ℝ) (n : ℕ) :
    G m p t y (n+1) = G m p t y n + C m p t y n -
      if n < m then 0 else C m p t y (n-m) := by
  rw [eq,eq m p t y n,diff]

theorem monoY (hp : 0 < p) {y z : ℝ} (le : y ≤ z) (n : ℕ) :
    G m p t y n ≤ G m p t z n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [eq,eq m p t z]
    apply sum_le_sum
    intro i hi
    apply Nat.cast_le.mpr
    apply Nat.floor_mono
    unfold w
    rw [div_le_div_iff_of_pos_right hp]
    linarith [ih i (mem_Ico.mp hi).2]

theorem monoN (hp : 0 < p) (ht : 0 ≤ t) (y : ℝ) :
    Monotone (G m p t y) := by
  suffices ∀ j i : ℕ, i ≤ j → G m p t y i ≤ G m p t y j from fun i j h => this j i h
  intro j
  induction j with
  | zero => intro i h; have : i = 0 := by omega
            subst i; exact le_rfl
  | succ j ih =>
    intro i h
    by_cases e : i = j+1
    · subst i; exact le_rfl
    apply le_trans (ih i (by omega))
    rw [step]
    apply le_sub_iff_add_le.mpr
    apply add_le_add le_rfl
    split
    · exact Nat.cast_nonneg _
    · apply Nat.cast_le.mpr
      apply Nat.floor_mono
      unfold w
      rw [div_le_div_iff_of_pos_right hp]
      have a : ((j-m : ℕ):ℝ) ≤ j := Nat.cast_le.mpr (Nat.sub_le _ _)
      linarith [ih (j-m) (Nat.sub_le _ _),mul_le_mul_of_nonneg_right a ht]

theorem shift (hp : 0 < p) (y : ℝ) (n : ℕ) :
    G m p t (y+t) n ≤ G m p t y (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [eq,eq m p t y]
    unfold roll
    have h : ∑ i ∈ Ico (n-m) n, C m p t (y+t) i ≤
        ∑ i ∈ Ico (n-m) n, C m p t y (i+1) := by
      apply sum_le_sum
      intro i hi
      apply Nat.cast_le.mpr
      apply Nat.floor_mono
      unfold w
      rw [div_le_div_iff_of_pos_right hp]
      push_cast; linarith [ih i (mem_Ico.mp hi).2]
    rw [sum_Ico_add' (C m p t y)] at h
    apply le_trans h
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [mem_Ico] at hi ⊢; omega
    · exact fun _ _ _ => Nat.cast_nonneg _

theorem stable (hp : 0 < p) (y : ℝ) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, y ≤ z → z < y+δ →
      ∀ i < n, C m p t z i = C m p t y i := by
  induction n with
  | zero => exact ⟨1,one_pos,by simp⟩
  | succ n ih =>
    obtain ⟨d,hd,h⟩ := ih
    let b := ((C m p t y n + 1)*p - (y+G m p t y n+n*t))
    have hb : 0 < b := sub_pos.mpr ((div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (w m p t y n)))
    refine ⟨min d b,lt_min hd hb,?_⟩
    intro z hz hzb i hi
    have hh := h z hz (by linarith [min_le_left d b])
    by_cases e : i < n
    · exact hh i e
    have he : i = n := by omega
    subst i
    have ge : G m p t z n = G m p t y n := by
      rw [eq,eq m p t y]
      exact sum_congr rfl fun j hj => hh j (mem_Ico.mp hj).2
    have l : w m p t y n ≤ w m p t z n := by
      unfold w; rw [ge,div_le_div_iff_of_pos_right hp]; linarith
    have u : w m p t z n < C m p t y n + 1 := by
      unfold w; rw [ge,div_lt_iff₀ hp]
      have hz' := min_le_right d b
      unfold b at hz' hzb
      linarith
    apply congrArg (Nat.cast : ℕ → ℝ)
    apply Nat.le_antisymm _ (Nat.floor_mono l)
    by_cases hn : 0 ≤ w m p t z n
    · have f := Nat.floor_le hn
      by_cases hle : ⌊w m p t z n⌋₊ ≤ ⌊w m p t y n⌋₊
      · exact hle
      have g : C m p t y n + 1 ≤ C m p t z n := by unfold C; exact_mod_cast (Nat.lt_of_not_ge hle)
      unfold C at g u; linarith
    · rw [Nat.floor_of_nonpos (le_of_not_ge hn)]; exact Nat.zero_le _
#print axioms stable
end FloorReal
