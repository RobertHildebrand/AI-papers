import JointCuts

namespace JointCuts
def coefficient (q : Nat) (x : Nat → Rat) (i : Nat) : Rat :=
  if i = 0 then 0 else if i = q-1 then 1 else
  if 2*i = q-1 then 1/2 else
  if i < (q-1)/2 then x i else 1-x (q-1-i)

theorem prefix_q17_1 (x : Nat → Rat)
    (hsub : ∀ i j : Nat, i+j < 17 →
      0 ≤ coefficient 17 x i + coefficient 17 x j - coefficient 17 x (i+j)) :
    (1 / 8 : Rat) ≤ coefficient 17 x 2 := by
  have h0 := Rat.mul_nonneg (show 0 ≤ (1 / 2 : Rat) from by grind) (hsub 2 2 (by decide))
  have h1 := Rat.mul_nonneg (show 0 ≤ (1 / 4 : Rat) from by grind) (hsub 4 4 (by decide))
  have htotal : 0 ≤ (1 / 2 : Rat) * (coefficient 17 x 2 + coefficient 17 x 2 - coefficient 17 x 4) + ((1 / 4 : Rat) * (coefficient 17 x 4 + coefficient 17 x 4 - coefficient 17 x 8) + (0)) := (Rat.add_nonneg h0 (Rat.add_nonneg h1 (show (0 : Rat) ≤ 0 from Rat.le_refl)))
  simp [coefficient] at htotal ⊢
  grind

theorem prefix_q17_2 (x : Nat → Rat)
    (hsub : ∀ i j : Nat, i+j < 17 →
      0 ≤ coefficient 17 x i + coefficient 17 x j - coefficient 17 x (i+j)) :
    (5 / 16 : Rat) ≤ coefficient 17 x 2 + coefficient 17 x 3 := by
  have h0 := Rat.mul_nonneg (show 0 ≤ (1 / 4 : Rat) from by grind) (hsub 2 2 (by decide))
  have h1 := Rat.mul_nonneg (show 0 ≤ (1 / 4 : Rat) from by grind) (hsub 2 3 (by decide))
  have h2 := Rat.mul_nonneg (show 0 ≤ (1 / 4 : Rat) from by grind) (hsub 2 5 (by decide))
  have h3 := Rat.mul_nonneg (show 0 ≤ (1 / 4 : Rat) from by grind) (hsub 3 3 (by decide))
  have h4 := Rat.mul_nonneg (show 0 ≤ (1 / 4 : Rat) from by grind) (hsub 3 6 (by decide))
  have h5 := Rat.mul_nonneg (show 0 ≤ (1 / 8 : Rat) from by grind) (hsub 4 4 (by decide))
  have htotal : 0 ≤ (1 / 4 : Rat) * (coefficient 17 x 2 + coefficient 17 x 2 - coefficient 17 x 4) + ((1 / 4 : Rat) * (coefficient 17 x 2 + coefficient 17 x 3 - coefficient 17 x 5) + ((1 / 4 : Rat) * (coefficient 17 x 2 + coefficient 17 x 5 - coefficient 17 x 7) + ((1 / 4 : Rat) * (coefficient 17 x 3 + coefficient 17 x 3 - coefficient 17 x 6) + ((1 / 4 : Rat) * (coefficient 17 x 3 + coefficient 17 x 6 - coefficient 17 x 9) + ((1 / 8 : Rat) * (coefficient 17 x 4 + coefficient 17 x 4 - coefficient 17 x 8) + (0)))))) := (Rat.add_nonneg h0 (Rat.add_nonneg h1 (Rat.add_nonneg h2 (Rat.add_nonneg h3 (Rat.add_nonneg h4 (Rat.add_nonneg h5 (show (0 : Rat) ≤ 0 from Rat.le_refl)))))))
  simp [coefficient] at htotal ⊢
  grind

theorem prefix_q17_3 (x : Nat → Rat)
    (hsub : ∀ i j : Nat, i+j < 17 →
      0 ≤ coefficient 17 x i + coefficient 17 x j - coefficient 17 x (i+j)) :
    (9 / 16 : Rat) ≤ coefficient 17 x 2 + coefficient 17 x 3 + coefficient 17 x 4 := by
  have h0 := Rat.mul_nonneg (show 0 ≤ (1 / 4 : Rat) from by grind) (hsub 2 2 (by decide))
  have h1 := Rat.mul_nonneg (show 0 ≤ (1 / 2 : Rat) from by grind) (hsub 2 3 (by decide))
  have h2 := Rat.mul_nonneg (show 0 ≤ (1 / 4 : Rat) from by grind) (hsub 3 3 (by decide))
  have h3 := Rat.mul_nonneg (show 0 ≤ (5 / 8 : Rat) from by grind) (hsub 4 4 (by decide))
  have h4 := Rat.mul_nonneg (show 0 ≤ (1 / 4 : Rat) from by grind) (hsub 5 5 (by decide))
  have htotal : 0 ≤ (1 / 4 : Rat) * (coefficient 17 x 2 + coefficient 17 x 2 - coefficient 17 x 4) + ((1 / 2 : Rat) * (coefficient 17 x 2 + coefficient 17 x 3 - coefficient 17 x 5) + ((1 / 4 : Rat) * (coefficient 17 x 3 + coefficient 17 x 3 - coefficient 17 x 6) + ((5 / 8 : Rat) * (coefficient 17 x 4 + coefficient 17 x 4 - coefficient 17 x 8) + ((1 / 4 : Rat) * (coefficient 17 x 5 + coefficient 17 x 5 - coefficient 17 x 10) + (0))))) := (Rat.add_nonneg h0 (Rat.add_nonneg h1 (Rat.add_nonneg h2 (Rat.add_nonneg h3 (Rat.add_nonneg h4 (show (0 : Rat) ≤ 0 from Rat.le_refl))))))
  simp [coefficient] at htotal ⊢
  grind

def weightedCount (patterns : List (List Nat × Rat)) (j : Nat) : Rat :=
  (patterns.map (fun p => p.2 * (p.1.count j : Rat))).foldr (· + ·) 0

def packingValid (capacity L : Nat) (patterns : List (List Nat × Rat)) : Prop :=
  (∀ p ∈ patterns, p.1.sum = capacity ∧ 0 < p.2 ∧
    ∀ j ∈ p.1, 2 ≤ j ∧ j ≤ L) ∧
  (∀ j : Fin (L-1), weightedCount patterns (j.val+2) = 1)

def packing_12_2 : List (List Nat × Rat) := [([2, 2, 2, 2, 2, 2], (1 / 6 : Rat))]
theorem packing_12_2_valid : packingValid 12 2 packing_12_2 := by
  constructor
  · simp [packing_12_2] <;> grind
  · intro j
    have h : j.val = 0 := by omega
    all_goals simp [h, weightedCount, packing_12_2] <;> grind
def packing_12_3 : List (List Nat × Rat) := [([2, 2, 2, 2, 2, 2], (1 / 6 : Rat)), ([3, 3, 3, 3], (1 / 4 : Rat))]
theorem packing_12_3_valid : packingValid 12 3 packing_12_3 := by
  constructor
  · simp [packing_12_3] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 := by omega
    rcases h with h | h
    all_goals simp [h, weightedCount, packing_12_3] <;> grind
def packing_12_4 : List (List Nat × Rat) := [([2, 2, 2, 2, 2, 2], (1 / 6 : Rat)), ([3, 3, 3, 3], (1 / 4 : Rat)), ([4, 4, 4], (1 / 3 : Rat))]
theorem packing_12_4_valid : packingValid 12 4 packing_12_4 := by
  constructor
  · simp [packing_12_4] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases h with h | h | h
    all_goals simp [h, weightedCount, packing_12_4] <;> grind
def packing_12_5 : List (List Nat × Rat) := [([2, 2, 3, 5], (1 / 2 : Rat)), ([3, 4, 5], (1 / 2 : Rat)), ([4, 4, 4], (1 / 6 : Rat))]
theorem packing_12_5_valid : packingValid 12 5 packing_12_5 := by
  constructor
  · simp [packing_12_5] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
    rcases h with h | h | h | h
    all_goals simp [h, weightedCount, packing_12_5] <;> grind
def packing_12_6 : List (List Nat × Rat) := [([2, 2, 3, 5], (1 / 2 : Rat)), ([3, 4, 5], (1 / 2 : Rat)), ([4, 4, 4], (1 / 6 : Rat)), ([6, 6], (1 / 2 : Rat))]
theorem packing_12_6_valid : packingValid 12 6 packing_12_6 := by
  constructor
  · simp [packing_12_6] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
    rcases h with h | h | h | h | h
    all_goals simp [h, weightedCount, packing_12_6] <;> grind
def packing_12_7 : List (List Nat × Rat) := [([2, 2, 2, 2, 2, 2], (1 / 6 : Rat)), ([3, 3, 3, 3], (1 / 4 : Rat)), ([4, 4, 4], (1 / 3 : Rat)), ([5, 7], (1 / 1 : Rat)), ([6, 6], (1 / 2 : Rat))]
theorem packing_12_7_valid : packingValid 12 7 packing_12_7 := by
  constructor
  · simp [packing_12_7] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 := by omega
    rcases h with h | h | h | h | h | h
    all_goals simp [h, weightedCount, packing_12_7] <;> grind
def packing_12_8 : List (List Nat × Rat) := [([2, 2, 2, 2, 2, 2], (1 / 6 : Rat)), ([3, 3, 3, 3], (1 / 4 : Rat)), ([4, 8], (1 / 1 : Rat)), ([5, 7], (1 / 1 : Rat)), ([6, 6], (1 / 2 : Rat))]
theorem packing_12_8_valid : packingValid 12 8 packing_12_8 := by
  constructor
  · simp [packing_12_8] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 := by omega
    rcases h with h | h | h | h | h | h | h
    all_goals simp [h, weightedCount, packing_12_8] <;> grind
def packing_12_9 : List (List Nat × Rat) := [([2, 2, 2, 2, 2, 2], (1 / 6 : Rat)), ([3, 9], (1 / 1 : Rat)), ([4, 8], (1 / 1 : Rat)), ([5, 7], (1 / 1 : Rat)), ([6, 6], (1 / 2 : Rat))]
theorem packing_12_9_valid : packingValid 12 9 packing_12_9 := by
  constructor
  · simp [packing_12_9] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 := by omega
    rcases h with h | h | h | h | h | h | h | h
    all_goals simp [h, weightedCount, packing_12_9] <;> grind
def packing_12_10 : List (List Nat × Rat) := [([2, 10], (1 / 1 : Rat)), ([3, 9], (1 / 1 : Rat)), ([4, 8], (1 / 1 : Rat)), ([5, 7], (1 / 1 : Rat)), ([6, 6], (1 / 2 : Rat))]
theorem packing_12_10_valid : packingValid 12 10 packing_12_10 := by
  constructor
  · simp [packing_12_10] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 := by omega
    rcases h with h | h | h | h | h | h | h | h | h
    all_goals simp [h, weightedCount, packing_12_10] <;> grind
def packing_14_2 : List (List Nat × Rat) := [([2, 2, 2, 2, 2, 2, 2], (1 / 7 : Rat))]
theorem packing_14_2_valid : packingValid 14 2 packing_14_2 := by
  constructor
  · simp [packing_14_2] <;> grind
  · intro j
    have h : j.val = 0 := by omega
    all_goals simp [h, weightedCount, packing_14_2] <;> grind
def packing_14_3 : List (List Nat × Rat) := [([2, 3, 3, 3, 3], (1 / 4 : Rat)), ([2, 2, 2, 2, 2, 2, 2], (3 / 28 : Rat))]
theorem packing_14_3_valid : packingValid 14 3 packing_14_3 := by
  constructor
  · simp [packing_14_3] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 := by omega
    rcases h with h | h
    all_goals simp [h, weightedCount, packing_14_3] <;> grind
def packing_14_4 : List (List Nat × Rat) := [([2, 3, 3, 3, 3], (1 / 4 : Rat)), ([2, 4, 4, 4], (1 / 3 : Rat)), ([2, 2, 2, 2, 2, 2, 2], (5 / 84 : Rat))]
theorem packing_14_4_valid : packingValid 14 4 packing_14_4 := by
  constructor
  · simp [packing_14_4] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases h with h | h | h
    all_goals simp [h, weightedCount, packing_14_4] <;> grind
def packing_14_5 : List (List Nat × Rat) := [([2, 3, 4, 5], (1 / 1 : Rat))]
theorem packing_14_5_valid : packingValid 14 5 packing_14_5 := by
  constructor
  · simp [packing_14_5] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
    rcases h with h | h | h | h
    all_goals simp [h, weightedCount, packing_14_5] <;> grind
def packing_14_6 : List (List Nat × Rat) := [([2, 3, 4, 5], (5 / 7 : Rat)), ([2, 6, 6], (2 / 7 : Rat)), ([3, 5, 6], (2 / 7 : Rat)), ([4, 4, 6], (1 / 7 : Rat))]
theorem packing_14_6_valid : packingValid 14 6 packing_14_6 := by
  constructor
  · simp [packing_14_6] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
    rcases h with h | h | h | h | h
    all_goals simp [h, weightedCount, packing_14_6] <;> grind
def packing_14_7 : List (List Nat × Rat) := [([2, 3, 4, 5], (5 / 7 : Rat)), ([2, 6, 6], (2 / 7 : Rat)), ([3, 5, 6], (2 / 7 : Rat)), ([4, 4, 6], (1 / 7 : Rat)), ([7, 7], (1 / 2 : Rat))]
theorem packing_14_7_valid : packingValid 14 7 packing_14_7 := by
  constructor
  · simp [packing_14_7] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 := by omega
    rcases h with h | h | h | h | h | h
    all_goals simp [h, weightedCount, packing_14_7] <;> grind
def packing_14_8 : List (List Nat × Rat) := [([2, 4, 8], (1 / 1 : Rat)), ([3, 5, 6], (1 / 1 : Rat)), ([7, 7], (1 / 2 : Rat))]
theorem packing_14_8_valid : packingValid 14 8 packing_14_8 := by
  constructor
  · simp [packing_14_8] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 := by omega
    rcases h with h | h | h | h | h | h | h
    all_goals simp [h, weightedCount, packing_14_8] <;> grind
def packing_14_9 : List (List Nat × Rat) := [([2, 3, 3, 3, 3], (1 / 4 : Rat)), ([2, 4, 4, 4], (1 / 3 : Rat)), ([2, 2, 2, 2, 2, 2, 2], (5 / 84 : Rat)), ([5, 9], (1 / 1 : Rat)), ([6, 8], (1 / 1 : Rat)), ([7, 7], (1 / 2 : Rat))]
theorem packing_14_9_valid : packingValid 14 9 packing_14_9 := by
  constructor
  · simp [packing_14_9] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 := by omega
    rcases h with h | h | h | h | h | h | h | h
    all_goals simp [h, weightedCount, packing_14_9] <;> grind
def packing_14_10 : List (List Nat × Rat) := [([2, 3, 3, 3, 3], (1 / 4 : Rat)), ([2, 2, 2, 2, 2, 2, 2], (3 / 28 : Rat)), ([4, 10], (1 / 1 : Rat)), ([5, 9], (1 / 1 : Rat)), ([6, 8], (1 / 1 : Rat)), ([7, 7], (1 / 2 : Rat))]
theorem packing_14_10_valid : packingValid 14 10 packing_14_10 := by
  constructor
  · simp [packing_14_10] <;> grind
  · intro j
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 := by omega
    rcases h with h | h | h | h | h | h | h | h | h
    all_goals simp [h, weightedCount, packing_14_10] <;> grind

#print axioms linear_certificate
#print axioms prefix_q17_1
#print axioms prefix_q17_2
#print axioms prefix_q17_3
#print axioms packing_12_2_valid
#print axioms packing_12_3_valid
#print axioms packing_12_4_valid
#print axioms packing_12_5_valid
#print axioms packing_12_6_valid
#print axioms packing_12_7_valid
#print axioms packing_12_8_valid
#print axioms packing_12_9_valid
#print axioms packing_12_10_valid
#print axioms packing_14_2_valid
#print axioms packing_14_3_valid
#print axioms packing_14_4_valid
#print axioms packing_14_5_valid
#print axioms packing_14_6_valid
#print axioms packing_14_7_valid
#print axioms packing_14_8_valid
#print axioms packing_14_9_valid
#print axioms packing_14_10_valid
end JointCuts
