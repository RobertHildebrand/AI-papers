import JointCuts

open Std Lean.Grind
namespace JointCuts
attribute [local instance] Semiring.natCast Ring.intCast
section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def valueSum (p : Nat → R) : List Nat → R
  | [] => 0
  | j :: js => p j + valueSum p js

theorem subadd_list (p : Nat → R) (d : Nat) (hzero : p 0 = 0)
    (hsub : ∀ i j, i+j ≤ d → p (i+j) ≤ p i + p j)
    (xs : List Nat) (hsize : xs.sum ≤ d) : p xs.sum ≤ valueSum p xs := by
  induction xs with
  | nil => simp [valueSum, hzero]
  | cons i xs ih =>
    have htail : xs.sum ≤ d := by simp only [List.sum_cons] at hsize; omega
    have hstep := hsub i xs.sum (by simpa using hsize)
    have hi := ih htail
    simp only [List.sum_cons, valueSum]
    grind

theorem subadd_repeat (p : Nat → R) (d B n : Nat) (hzero : p 0 = 0)
    (hsub : ∀ i j, i+j ≤ d → p (i+j) ≤ p i + p j)
    (hsize : n*B ≤ d) : p (n*B) ≤ (n : R)*p B := by
  induction n with
  | zero => simp [hzero, Semiring.natCast_zero, Semiring.zero_mul]
  | succ n ih =>
    have heq : (n+1)*B = n*B+B := by exact Nat.succ_mul n B
    have hn : n*B ≤ d := by rw [heq] at hsize; omega
    have hh := ih hn
    have hs := hsub (n*B) B (by rw [heq] at hsize; exact hsize)
    rw [heq]
    simp only [Semiring.natCast_add, Semiring.natCast_one]
    grind


theorem base_12_2 (p : Nat → R) (d : Nat) (hd : 12 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    2 * p 12 ≤ 12 * (p 2) := by
  have h0 := subadd_list p d hz hs [2, 2, 2, 2, 2, 2] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  grind

theorem base_12_3 (p : Nat → R) (d : Nat) (hd : 12 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    5 * p 12 ≤ 12 * (p 2 + p 3) := by
  have h0 := subadd_list p d hz hs [2, 2, 2, 2, 2, 2] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [3, 3, 3, 3] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  grind

theorem base_12_4 (p : Nat → R) (d : Nat) (hd : 12 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    9 * p 12 ≤ 12 * (p 2 + p 3 + p 4) := by
  have h0 := subadd_list p d hz hs [2, 2, 2, 2, 2, 2] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [3, 3, 3, 3] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [4, 4, 4] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  grind

theorem base_12_5 (p : Nat → R) (d : Nat) (hd : 12 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    14 * p 12 ≤ 12 * (p 2 + p 3 + p 4 + p 5) := by
  have h0 := subadd_list p d hz hs [2, 2, 3, 5] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [3, 4, 5] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [4, 4, 4] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  grind

theorem base_12_6 (p : Nat → R) (d : Nat) (hd : 12 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    20 * p 12 ≤ 12 * (p 2 + p 3 + p 4 + p 5 + p 6) := by
  have h0 := subadd_list p d hz hs [2, 2, 3, 5] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [3, 4, 5] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [4, 4, 4] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  have h3 := subadd_list p d hz hs [6, 6] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h3
  grind

theorem base_12_7 (p : Nat → R) (d : Nat) (hd : 12 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    27 * p 12 ≤ 12 * (p 2 + p 3 + p 4 + p 5 + p 6 + p 7) := by
  have h0 := subadd_list p d hz hs [2, 2, 2, 2, 2, 2] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [3, 3, 3, 3] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [4, 4, 4] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  have h3 := subadd_list p d hz hs [5, 7] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h3
  have h4 := subadd_list p d hz hs [6, 6] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h4
  grind

theorem base_12_8 (p : Nat → R) (d : Nat) (hd : 12 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    35 * p 12 ≤ 12 * (p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8) := by
  have h0 := subadd_list p d hz hs [2, 2, 2, 2, 2, 2] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [3, 3, 3, 3] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [4, 8] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  have h3 := subadd_list p d hz hs [5, 7] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h3
  have h4 := subadd_list p d hz hs [6, 6] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h4
  grind

theorem base_12_9 (p : Nat → R) (d : Nat) (hd : 12 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    44 * p 12 ≤ 12 * (p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8 + p 9) := by
  have h0 := subadd_list p d hz hs [2, 2, 2, 2, 2, 2] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [3, 9] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [4, 8] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  have h3 := subadd_list p d hz hs [5, 7] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h3
  have h4 := subadd_list p d hz hs [6, 6] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h4
  grind

theorem base_12_10 (p : Nat → R) (d : Nat) (hd : 12 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    54 * p 12 ≤ 12 * (p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8 + p 9 + p 10) := by
  have h0 := subadd_list p d hz hs [2, 10] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [3, 9] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [4, 8] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  have h3 := subadd_list p d hz hs [5, 7] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h3
  have h4 := subadd_list p d hz hs [6, 6] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h4
  grind

theorem base_14_2 (p : Nat → R) (d : Nat) (hd : 14 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    2 * p 14 ≤ 14 * (p 2) := by
  have h0 := subadd_list p d hz hs [2, 2, 2, 2, 2, 2, 2] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  grind

theorem base_14_3 (p : Nat → R) (d : Nat) (hd : 14 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    5 * p 14 ≤ 14 * (p 2 + p 3) := by
  have h0 := subadd_list p d hz hs [2, 3, 3, 3, 3] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [2, 2, 2, 2, 2, 2, 2] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  grind

theorem base_14_4 (p : Nat → R) (d : Nat) (hd : 14 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    9 * p 14 ≤ 14 * (p 2 + p 3 + p 4) := by
  have h0 := subadd_list p d hz hs [2, 3, 3, 3, 3] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [2, 4, 4, 4] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [2, 2, 2, 2, 2, 2, 2] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  grind

theorem base_14_5 (p : Nat → R) (d : Nat) (hd : 14 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    14 * p 14 ≤ 14 * (p 2 + p 3 + p 4 + p 5) := by
  have h0 := subadd_list p d hz hs [2, 3, 4, 5] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  grind

theorem base_14_6 (p : Nat → R) (d : Nat) (hd : 14 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    20 * p 14 ≤ 14 * (p 2 + p 3 + p 4 + p 5 + p 6) := by
  have h0 := subadd_list p d hz hs [2, 3, 4, 5] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [2, 6, 6] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [3, 5, 6] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  have h3 := subadd_list p d hz hs [4, 4, 6] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h3
  grind

theorem base_14_7 (p : Nat → R) (d : Nat) (hd : 14 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    27 * p 14 ≤ 14 * (p 2 + p 3 + p 4 + p 5 + p 6 + p 7) := by
  have h0 := subadd_list p d hz hs [2, 3, 4, 5] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [2, 6, 6] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [3, 5, 6] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  have h3 := subadd_list p d hz hs [4, 4, 6] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h3
  have h4 := subadd_list p d hz hs [7, 7] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h4
  grind

theorem base_14_8 (p : Nat → R) (d : Nat) (hd : 14 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    35 * p 14 ≤ 14 * (p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8) := by
  have h0 := subadd_list p d hz hs [2, 4, 8] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [3, 5, 6] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [7, 7] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  grind

theorem base_14_9 (p : Nat → R) (d : Nat) (hd : 14 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    44 * p 14 ≤ 14 * (p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8 + p 9) := by
  have h0 := subadd_list p d hz hs [2, 3, 3, 3, 3] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [2, 4, 4, 4] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [2, 2, 2, 2, 2, 2, 2] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  have h3 := subadd_list p d hz hs [5, 9] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h3
  have h4 := subadd_list p d hz hs [6, 8] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h4
  have h5 := subadd_list p d hz hs [7, 7] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h5
  grind

theorem base_14_10 (p : Nat → R) (d : Nat) (hd : 14 ≤ d)
    (hz : p 0 = 0) (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    54 * p 14 ≤ 14 * (p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8 + p 9 + p 10) := by
  have h0 := subadd_list p d hz hs [2, 3, 3, 3, 3] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h0
  have h1 := subadd_list p d hz hs [2, 2, 2, 2, 2, 2, 2] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h1
  have h2 := subadd_list p d hz hs [4, 10] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h2
  have h3 := subadd_list p d hz hs [5, 9] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h3
  have h4 := subadd_list p d hz hs [6, 8] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h4
  have h5 := subadd_list p d hz hs [7, 7] (by simp; omega)
  simp only [List.sum_cons, List.sum_nil, valueSum] at h5
  grind


/-- Two capacity bounds imply a bound in every covered dimension. -/
theorem combine_capacities (p : Nat → R) (d : Nat) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j)
    (S T : R) (hS : 0 ≤ S)
    (h12 : S*p 12 ≤ 12*T) (h14 : S*p 14 ≤ 14*T) :
    S ≤ (d : R)*T := by
  obtain ⟨a,b,hab⟩ := capacities_cover d hd he
  have heq : a*12+b*14=d := by omega
  have ha := subadd_repeat p d 12 a hz hs (by omega)
  have hb := subadd_repeat p d 14 b hz hs (by omega)
  have hh := hs (a*12) (b*14) (by omega)
  rw [heq, hone] at hh
  have hsum : (1 : R) ≤ (a : R)*p 12+(b : R)*p 14 := by grind
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hsum hS
  have hma := OrderedRing.mul_le_mul_of_nonneg_left h12
    (show (0 : R) ≤ (a : R) from OrderedRing.natCast_nonneg)
  have hmb := OrderedRing.mul_le_mul_of_nonneg_left h14
    (show (0 : R) ≤ (b : R) from OrderedRing.natCast_nonneg)
  have hc : (d : R) = 12*(a : R)+14*(b : R) := by
    rw [hab, Semiring.natCast_add, Semiring.natCast_mul, Semiring.natCast_mul]
    grind
  have hadd := OrderedAdd.add_le_add hma hmb
  have hleft : (a : R)*(S*p 12)+(b : R)*(S*p 14) =
      S*((a : R)*p 12+(b : R)*p 14) := by grind only
  have hright : (a : R)*(12*T)+(b : R)*(14*T) = (d : R)*T := by
    rw [hc]
    grind only
  rw [hleft, hright] at hadd
  have hm' : S ≤ S*((a : R)*p 12+(b : R)*p 14) := by
    simpa [Semiring.mul_one] using hm
  grind only

theorem prefix_all_2 (p : Nat → R) (d : Nat) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    2 ≤ (d : R)*(p 2) := by
  exact combine_capacities p d hd he hz hone hs 2 _ (by grind)
    (base_12_2 p d (by omega) hz hs) (base_14_2 p d (by omega) hz hs)

theorem prefix_all_3 (p : Nat → R) (d : Nat) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    5 ≤ (d : R)*(p 2 + p 3) := by
  exact combine_capacities p d hd he hz hone hs 5 _ (by grind)
    (base_12_3 p d (by omega) hz hs) (base_14_3 p d (by omega) hz hs)

theorem prefix_all_4 (p : Nat → R) (d : Nat) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    9 ≤ (d : R)*(p 2 + p 3 + p 4) := by
  exact combine_capacities p d hd he hz hone hs 9 _ (by grind)
    (base_12_4 p d (by omega) hz hs) (base_14_4 p d (by omega) hz hs)

theorem prefix_all_5 (p : Nat → R) (d : Nat) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    14 ≤ (d : R)*(p 2 + p 3 + p 4 + p 5) := by
  exact combine_capacities p d hd he hz hone hs 14 _ (by grind)
    (base_12_5 p d (by omega) hz hs) (base_14_5 p d (by omega) hz hs)

theorem prefix_all_6 (p : Nat → R) (d : Nat) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    20 ≤ (d : R)*(p 2 + p 3 + p 4 + p 5 + p 6) := by
  exact combine_capacities p d hd he hz hone hs 20 _ (by grind)
    (base_12_6 p d (by omega) hz hs) (base_14_6 p d (by omega) hz hs)

theorem prefix_all_7 (p : Nat → R) (d : Nat) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    27 ≤ (d : R)*(p 2 + p 3 + p 4 + p 5 + p 6 + p 7) := by
  exact combine_capacities p d hd he hz hone hs 27 _ (by grind)
    (base_12_7 p d (by omega) hz hs) (base_14_7 p d (by omega) hz hs)

theorem prefix_all_8 (p : Nat → R) (d : Nat) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    35 ≤ (d : R)*(p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8) := by
  exact combine_capacities p d hd he hz hone hs 35 _ (by grind)
    (base_12_8 p d (by omega) hz hs) (base_14_8 p d (by omega) hz hs)

theorem prefix_all_9 (p : Nat → R) (d : Nat) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    44 ≤ (d : R)*(p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8 + p 9) := by
  exact combine_capacities p d hd he hz hone hs 44 _ (by grind)
    (base_12_9 p d (by omega) hz hs) (base_14_9 p d (by omega) hz hs)

theorem prefix_all_10 (p : Nat → R) (d : Nat) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    54 ≤ (d : R)*(p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8 + p 9 + p 10) := by
  exact combine_capacities p d hd he hz hone hs 54 _ (by grind)
    (base_12_10 p d (by omega) hz hs) (base_14_10 p d (by omega) hz hs)


/-- The first n terms p 2, ..., p (n+1). -/
def prefixTotal (p : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => prefixTotal p n + p (n+2)

/-- The complete nine-prefix statement, with denominators cleared. -/
theorem nine_prefix (p : Nat → R) (d L : Nat) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hL : 2 ≤ L ∧ L ≤ 10)
    (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    (L : R)*((L : R)+1)/2-1 ≤ (d : R)*prefixTotal p (L-1) := by
  have hcases : L=2 ∨ L=3 ∨ L=4 ∨ L=5 ∨ L=6 ∨ L=7 ∨ L=8 ∨ L=9 ∨ L=10 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h
  · subst L
    have hp := prefix_all_2 p d hd he hz hone hs
    simp only [prefixTotal, Semiring.natCast_eq_ofNat] at *
    grind only
  · subst L
    have hp := prefix_all_3 p d hd he hz hone hs
    simp only [prefixTotal, Semiring.natCast_eq_ofNat] at *
    grind only
  · subst L
    have hp := prefix_all_4 p d hd he hz hone hs
    simp only [prefixTotal, Semiring.natCast_eq_ofNat] at *
    grind only
  · subst L
    have hp := prefix_all_5 p d hd he hz hone hs
    simp only [prefixTotal, Semiring.natCast_eq_ofNat] at *
    grind only
  · subst L
    have hp := prefix_all_6 p d hd he hz hone hs
    simp only [prefixTotal, Semiring.natCast_eq_ofNat] at *
    grind only
  · subst L
    have hp := prefix_all_7 p d hd he hz hone hs
    simp only [prefixTotal, Semiring.natCast_eq_ofNat] at *
    grind only
  · subst L
    have hp := prefix_all_8 p d hd he hz hone hs
    simp only [prefixTotal, Semiring.natCast_eq_ofNat] at *
    grind only
  · subst L
    have hp := prefix_all_9 p d hd he hz hone hs
    simp only [prefixTotal, Semiring.natCast_eq_ofNat] at *
    grind only
  · subst L
    have hp := prefix_all_10 p d hd he hz hone hs
    simp only [prefixTotal, Semiring.natCast_eq_ofNat] at *
    grind only


/-- The same statement in the fractional form printed in the manuscript. -/
theorem nine_prefix_div (p : Nat → R) (d L : Nat) (hd : 60 ≤ d)
    (he : d % 2 = 0) (hL : 2 ≤ L ∧ L ≤ 10)
    (hz : p 0 = 0) (hone : p d = 1)
    (hs : ∀ i j, i+j ≤ d → p (i+j) ≤ p i+p j) :
    ((L : R)*((L : R)+1)/2-1)/(d : R) ≤ prefixTotal p (L-1) := by
  have hp := nine_prefix p d L hd he hL hz hone hs
  have hpos : (0 : R) < (d : R) := OrderedRing.pos_natCast_of_pos d (by omega)
  have hinv : (0 : R) ≤ (d : R)⁻¹ := by
    have := Field.IsOrdered.inv_pos_iff.mpr hpos
    grind only
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hp hinv
  have hne : (d : R) ≠ 0 := by grind only
  have hcancel : (d : R)⁻¹*((d : R)*prefixTotal p (L-1)) = prefixTotal p (L-1) := by
    rw [← Semiring.mul_assoc, Field.inv_mul_cancel hne, Semiring.one_mul]
  rw [hcancel] at hm
  simpa [Field.div_eq_mul_inv, CommSemiring.mul_comm] using hm

#print axioms nine_prefix
#print axioms nine_prefix_div
end OrderedField
end JointCuts
