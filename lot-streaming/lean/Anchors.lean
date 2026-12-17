import Std
namespace Anchors
-- Times in ticks. C = (m+J)R, R=t+1. Positions are zero based.
theorem noSplit {t B C extra : Nat} (large : B < t)
    (stage : C + extra*t ≤ C+B) : extra = 0 := by
  by_cases h : extra = 0
  · exact h
  have := Nat.mul_le_mul_right t (show 1 ≤ extra by omega)
  omega

theorem forced {m R C B : Nat} (pos len : Nat → Nat)
    (big : B < R)
    (lengths : ∀ i, i < m → (i+1)*R + len i = C)
    (distinct : ∀ i j, i < m → j < m → pos i = pos j → i = j)
    (deadline : ∀ i, i < m → (pos i+1)*R + len i ≤ C+B) :
    ∀ i, i < m → pos i = i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have e := lengths i hi
    have h := deadline i hi
    rcases Nat.lt_trichotomy (pos i) i with l|eq|g
    · have := distinct i (pos i) hi (by omega) (ih (pos i) l (by omega)).symm
      omega
    · exact eq
    · have hmul := Nat.mul_le_mul_right R (show i+1+1 ≤ pos i+1 by omega)
      rw [Nat.succ_mul (i+1)] at hmul
      omega

theorem residual {start len load C B : Nat} (anchor : start + len = C) :
    start + len + load ≤ C+B ↔ load ≤ B := by omega

theorem separate {start len other C B : Nat} (anchor : start + len = C)
    (long : B < other) : ¬ start + len + other ≤ C+B := by omega

#print axioms forced
#print axioms noSplit
#print axioms residual
#print axioms separate
end Anchors
