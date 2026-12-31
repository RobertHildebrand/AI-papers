import Equivariant.TriangulationGeometry
import Equivariant.TriangulationTransport

namespace Equivariant

/-- The integer quotient/remainder decomposition gives the coarse triangle
containing each positively oriented refined triangle. -/
theorem positive_mesh_refines (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (i j : ℤ) :
    ∃ a b : ℤ, ∃ positive : Bool, triangle (m*q) i j true ⊆ triangle q a b positive := by
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let a : ℤ := i / (m : ℤ)
  let b : ℤ := j / (m : ℤ)
  let r : ℤ := i % (m : ℤ)
  let s : ℤ := j % (m : ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hmZ)
  have hs : 0 ≤ s := Int.emod_nonneg _ (ne_of_gt hmZ)
  have hrm : r+1 ≤ (m : ℤ) := by have := Int.emod_lt_of_pos i hmZ; omega
  have hsm : s+1 ≤ (m : ℤ) := by have := Int.emod_lt_of_pos j hmZ; omega
  have hi : (m : ℤ)*a+r = i := Int.mul_ediv_add_emod _ _
  have hj : (m : ℤ)*b+s = j := Int.mul_ediv_add_emod _ _
  have hiR : (m : ℝ)*a+r = i := by exact_mod_cast hi
  have hjR : (m : ℝ)*b+s = j := by exact_mod_cast hj
  have hrR : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have hrmR : (r : ℝ)+1 ≤ m := by exact_mod_cast hrm
  have hsmR : (s : ℝ)+1 ≤ m := by exact_mod_cast hsm
  by_cases hsplit : r+s+1 ≤ (m : ℤ)
  · refine ⟨a,b,true,?_⟩
    intro x hx
    rw [triangle_positive_iff (m*q) (Nat.mul_pos hm hq)] at hx
    rw [triangle_positive_iff q hq]
    simp only [Nat.cast_mul] at hx
    have hsplitR : (r:ℝ)+s+1 ≤ m := by exact_mod_cast hsplit
    constructor
    · nlinarith [hx.1]
    constructor
    · nlinarith [hx.2.1]
    · nlinarith [hx.2.2]
  · refine ⟨a+1,b+1,false,?_⟩
    intro x hx
    rw [triangle_positive_iff (m*q) (Nat.mul_pos hm hq)] at hx
    rw [triangle_negative_iff q hq]
    simp only [Nat.cast_mul] at hx
    simp only [Int.cast_add, Int.cast_one]
    have hsplitZ : (m : ℤ) ≤ r+s := by omega
    have hsplitR : (m : ℝ) ≤ r+s := by exact_mod_cast hsplitZ
    constructor
    · nlinarith [hx.2.1, hx.2.2]
    constructor
    · nlinarith [hx.1, hx.2.2]
    · nlinarith [hx.1, hx.2.1]

/-- Every refined triangle, with either orientation, is contained in a
coarse triangle. The negatively oriented case is a central reflection. -/
theorem mesh_refines (q m : ℕ) (hq : 0 < q) (hm : 0 < m)
    (i j : ℤ) (positive : Bool) :
    ∃ a b : ℤ, ∃ orientation : Bool,
      triangle (m*q) i j positive ⊆ triangle q a b orientation := by
  cases positive
  · obtain ⟨a,b,o,h⟩ := positive_mesh_refines q m hq hm (-i) (-j)
    refine ⟨-a,-b,!o,?_⟩
    intro x hx
    have hx' : -x ∈ triangle (m*q) (-i) (-j) true := by
      simpa only [Int.cast_zero, zero_div, zero_sub, Bool.not_false,
        show ((0:ℝ),(0:ℝ)) = (0:Point) from rfl, add_zero] using
        (triangle_reflect (k:=0) (l:=0) hx)
    have hx'' := triangle_reflect (k:=0) (l:=0) (h hx')
    simpa only [Int.cast_zero, zero_div, zero_sub, neg_neg,
      show ((0:ℝ),(0:ℝ)) = (0:Point) from rfl, add_zero] using hx''
  · exact positive_mesh_refines q m hq hm i j

end Equivariant
