import Equivariant.TriangulationGeometry

namespace Equivariant

/-- The nodal hat at (1,1) on the unit triangular mesh. Its support is the
six incident triangles, bounded by x=0, x=2, y=0, y=2, x+y=1, x+y=3. -/
def nodalHat (x y : ℝ) : ℝ :=
  max 0 (min (1-|x-1|) (min (1-|y-1|) (1-|x+y-2|)))

lemma nodalHat_nonneg (x y : ℝ) : 0 ≤ nodalHat x y := le_max_left _ _

lemma nodalHat_zero_x (x y : ℝ) (h : x ≤ 0 ∨ 2 ≤ x) : nodalHat x y=0 := by
  apply max_eq_left
  apply (min_le_left _ _).trans
  rcases h with h | h
  · linarith [neg_le_abs (x-1)]
  · linarith [le_abs_self (x-1)]

lemma nodalHat_zero_y (x y : ℝ) (h : y ≤ 0 ∨ 2 ≤ y) : nodalHat x y=0 := by
  apply max_eq_left
  apply ((min_le_right _ _).trans (min_le_left _ _)).trans
  rcases h with h | h
  · linarith [neg_le_abs (y-1)]
  · linarith [le_abs_self (y-1)]

lemma nodalHat_zero_sum (x y : ℝ) (h : x+y ≤ 1 ∨ 3 ≤ x+y) : nodalHat x y=0 := by
  apply max_eq_left
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  rcases h with h | h
  · linarith [neg_le_abs (x+y-2)]
  · linarith [le_abs_self (x+y-2)]

private lemma max_min_first (a b c : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ b) (h2 : a ≤ c) :
    max 0 (min a (min b c))=a := by rw [min_eq_left (le_min h1 h2),max_eq_right h0]

private lemma max_min_second (a b c : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ a) (h2 : b ≤ c) :
    max 0 (min a (min b c))=b := by rw [min_eq_left h2,min_eq_right h1,max_eq_right h0]

private lemma max_min_third (a b c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ a) (h2 : c ≤ b) :
    max 0 (min a (min b c))=c := by rw [min_eq_right h2,min_eq_right h1,max_eq_right h0]

lemma nodalHat_pos11 (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : x+y ≤ 3) :
    nodalHat x y=3-x-y := by
  unfold nodalHat
  rw [abs_of_nonneg (by linarith : 0 ≤ x-1),abs_of_nonneg (by linarith : 0 ≤ y-1),
    abs_of_nonneg (by linarith : 0 ≤ x+y-2)]
  rw [max_min_third _ _ _ (by linarith) (by linarith) (by linarith)]
  ring

lemma nodalHat_pos01 (x y : ℝ) (hx : 0 ≤ x) (hy : 1 ≤ y) (hs : x+y ≤ 2) :
    nodalHat x y=x := by
  unfold nodalHat
  rw [abs_of_nonpos (by linarith : x-1 ≤ 0),abs_of_nonneg (by linarith : 0 ≤ y-1),
    abs_of_nonpos (by linarith : x+y-2 ≤ 0)]
  rw [max_min_first _ _ _ (by linarith) (by linarith) (by linarith)]
  ring

lemma nodalHat_pos10 (x y : ℝ) (hx : 1 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 2) :
    nodalHat x y=y := by
  unfold nodalHat
  rw [abs_of_nonneg (by linarith : 0 ≤ x-1),abs_of_nonpos (by linarith : y-1 ≤ 0),
    abs_of_nonpos (by linarith : x+y-2 ≤ 0)]
  rw [max_min_second _ _ _ (by linarith) (by linarith) (by linarith)]
  ring

lemma nodalHat_neg11 (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) (hs : 1 ≤ x+y) :
    nodalHat x y=x+y-1 := by
  unfold nodalHat
  rw [abs_of_nonpos (by linarith : x-1 ≤ 0),abs_of_nonpos (by linarith : y-1 ≤ 0),
    abs_of_nonpos (by linarith : x+y-2 ≤ 0)]
  rw [max_min_third _ _ _ (by linarith) (by linarith) (by linarith)]
  ring

lemma nodalHat_neg21 (x y : ℝ) (hx : x ≤ 2) (hy : y ≤ 1) (hs : 2 ≤ x+y) :
    nodalHat x y=2-x := by
  unfold nodalHat
  rw [abs_of_nonneg (by linarith : 0 ≤ x-1),abs_of_nonpos (by linarith : y-1 ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ x+y-2)]
  rw [max_min_first _ _ _ (by linarith) (by linarith) (by linarith)]
  ring

lemma nodalHat_neg12 (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 2) (hs : 2 ≤ x+y) :
    nodalHat x y=2-y := by
  unfold nodalHat
  rw [abs_of_nonpos (by linarith : x-1 ≤ 0),abs_of_nonneg (by linarith : 0 ≤ y-1),
    abs_of_nonneg (by linarith : 0 ≤ x+y-2)]
  rw [max_min_second _ _ _ (by linarith) (by linarith) (by linarith)]
  ring

/-- Three incident positively oriented cells have nonzero formulas; every
other positive cell carries the zero function. -/
theorem nodalHat_positive_cell (i j : ℤ) : ∃ a b c : ℝ,
    ∀ x y : ℝ, (i:ℝ) ≤ x → (j:ℝ) ≤ y → x+y ≤ i+j+1 →
      nodalHat x y=a*x+b*y+c := by
  by_cases hi0 : i < 0
  · refine ⟨0,0,0,?_⟩
    intro x y hx hy hs
    have hi : (i:ℝ)+1 ≤ 0 := by exact_mod_cast (show i+1 ≤ 0 by omega)
    rw [nodalHat_zero_x x y (Or.inl (by linarith))]
    ring
  by_cases hi2 : 1 < i
  · refine ⟨0,0,0,?_⟩
    intro x y hx hy hs
    have hi : (2:ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    rw [nodalHat_zero_x x y (Or.inr (by linarith))]
    ring
  by_cases hj0 : j < 0
  · refine ⟨0,0,0,?_⟩
    intro x y hx hy hs
    have hj : (j:ℝ)+1 ≤ 0 := by exact_mod_cast (show j+1 ≤ 0 by omega)
    rw [nodalHat_zero_y x y (Or.inl (by linarith))]
    ring
  by_cases hj2 : 1 < j
  · refine ⟨0,0,0,?_⟩
    intro x y hx hy hs
    have hj : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    rw [nodalHat_zero_y x y (Or.inr (by linarith))]
    ring
  have hi : 0 ≤ i := by omega
  have hi' : i ≤ 1 := by omega
  have hj : 0 ≤ j := by omega
  have hj' : j ≤ 1 := by omega
  interval_cases i <;> interval_cases j
  · refine ⟨0,0,0,?_⟩
    intro x y hx hy hs
    rw [nodalHat_zero_sum x y (Or.inl (by norm_num at hs; exact hs))]
    ring
  · refine ⟨1,0,0,?_⟩
    intro x y hx hy hs
    rw [nodalHat_pos01 x y (by simpa using hx) (by simpa using hy) (by norm_num at hs; exact hs)]
    ring
  · refine ⟨0,1,0,?_⟩
    intro x y hx hy hs
    rw [nodalHat_pos10 x y (by simpa using hx) (by simpa using hy) (by norm_num at hs; exact hs)]
    ring
  · refine ⟨-1,-1,3,?_⟩
    intro x y hx hy hs
    rw [nodalHat_pos11 x y (by simpa using hx) (by simpa using hy) (by norm_num at hs; exact hs)]
    ring


/-- The other three incident triangles are negatively oriented. -/
theorem nodalHat_negative_cell (i j : ℤ) : ∃ a b c : ℝ,
    ∀ x y : ℝ, x ≤ (i:ℝ) → y ≤ (j:ℝ) → i+j-1 ≤ x+y →
      nodalHat x y=a*x+b*y+c := by
  by_cases hi0 : i < 1
  · refine ⟨0,0,0,?_⟩
    intro x y hx hy hs
    have hi : (i:ℝ) ≤ 0 := by exact_mod_cast (show i ≤ 0 by omega)
    rw [nodalHat_zero_x x y (Or.inl (by linarith))]
    ring
  by_cases hi2 : 2 < i
  · refine ⟨0,0,0,?_⟩
    intro x y hx hy hs
    have hi : (3:ℝ) ≤ i := by exact_mod_cast (show 3 ≤ i by omega)
    rw [nodalHat_zero_x x y (Or.inr (by linarith))]
    ring
  by_cases hj0 : j < 1
  · refine ⟨0,0,0,?_⟩
    intro x y hx hy hs
    have hj : (j:ℝ) ≤ 0 := by exact_mod_cast (show j ≤ 0 by omega)
    rw [nodalHat_zero_y x y (Or.inl (by linarith))]
    ring
  by_cases hj2 : 2 < j
  · refine ⟨0,0,0,?_⟩
    intro x y hx hy hs
    have hj : (3:ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
    rw [nodalHat_zero_y x y (Or.inr (by linarith))]
    ring
  have hi : 1 ≤ i := by omega
  have hi' : i ≤ 2 := by omega
  have hj : 1 ≤ j := by omega
  have hj' : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j
  · refine ⟨1,1,-1,?_⟩
    intro x y hx hy hs
    rw [nodalHat_neg11 x y (by simpa using hx) (by simpa using hy) (by norm_num at hs; exact hs)]
    ring
  · refine ⟨0,-1,2,?_⟩
    intro x y hx hy hs
    rw [nodalHat_neg12 x y (by simpa using hx) (by simpa using hy) (by norm_num at hs; exact hs)]
    ring
  · refine ⟨-1,0,2,?_⟩
    intro x y hx hy hs
    rw [nodalHat_neg21 x y (by simpa using hx) (by simpa using hy) (by norm_num at hs; exact hs)]
    ring
  · refine ⟨0,0,0,?_⟩
    intro x y hx hy hs
    rw [nodalHat_zero_sum x y (Or.inr (by norm_num at hs; exact hs))]
    ring

/-- Refined nodal tent at (1/m,1/m). -/
def interiorTent (m : ℕ) (x : Point) : ℝ := nodalHat ((m:ℝ)*x.1) ((m:ℝ)*x.2)

lemma interiorTent_continuous (m : ℕ) : Continuous (interiorTent m) := by
  unfold interiorTent nodalHat
  fun_prop

/-- Global piecewise linearity on the actual standard triangular mesh. -/
theorem interiorTent_piecewiseAffine (m : ℕ) (hm : 0 < m) :
    PiecewiseAffine m (interiorTent m) := by
  refine ⟨interiorTent_continuous m,?_⟩
  intro i j positive
  cases positive
  · obtain ⟨a,b,c,h⟩ := nodalHat_negative_cell i j
    refine ⟨a*m,b*m,c,?_⟩
    intro x hx
    rw [triangle_negative_iff m hm] at hx
    unfold interiorTent
    rw [h _ _ hx.1 hx.2.1 (by nlinarith [hx.2.2])]
    ring
  · obtain ⟨a,b,c,h⟩ := nodalHat_positive_cell i j
    refine ⟨a*m,b*m,c,?_⟩
    intro x hx
    rw [triangle_positive_iff m hm] at hx
    unfold interiorTent
    rw [h _ _ hx.1 hx.2.1 (by nlinarith [hx.2.2])]
    ring

lemma interiorTent_peak (m : ℕ) (hm : 0 < m) :
    interiorTent m (1/(m:ℝ),1/(m:ℝ))=1 := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simp [interiorTent,nodalHat,hm0]
  norm_num

/-- The tent vanishes on all three boundary lines of T. -/
theorem interiorTent_boundary (m : ℕ) (hm : 3 ≤ m) (x : Point)
    (hx : x.1=0 ∨ x.2=0 ∨ x.1+x.2=1) : interiorTent m x=0 := by
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  unfold interiorTent
  rcases hx with hx | hx | hx
  · apply nodalHat_zero_x
    left
    rw [hx,mul_zero]
  · apply nodalHat_zero_y
    left
    rw [hx,mul_zero]
  · apply nodalHat_zero_sum
    right
    nlinarith

/-- No support leaks outside the coarse triangle when m >= 3. -/
theorem interiorTent_outside (m : ℕ) (hm : 3 ≤ m) (x : Point)
    (hx : x ∉ standardTriangle) : interiorTent m x=0 := by
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  simp only [standardTriangle,Set.mem_ofPred_eq,not_and_or,not_le] at hx
  unfold interiorTent
  rcases hx with hx | hx | hx
  · exact nodalHat_zero_x _ _ (Or.inl (by nlinarith))
  · exact nodalHat_zero_y _ _ (Or.inl (by nlinarith))
  · exact nodalHat_zero_sum _ _ (Or.inr (by nlinarith))

/-- The complete normalized free-interior witness, including its location
on the refined grid, strict interior inequalities, and zero boundary. -/
theorem free_interior_witness (m : ℕ) (hm : 3 ≤ m) :
    ∃ u : Point → ℝ, PiecewiseAffine m u ∧
      (∀ x, x.1=0 ∨ x.2=0 ∨ x.1+x.2=1 → u x=0) ∧
      (∀ x, x ∉ standardTriangle → u x=0) ∧
      ∃ z : Point, OnGrid m z ∧ 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1 ∧ u z=1 := by
  refine ⟨interiorTent m,interiorTent_piecewiseAffine m (by omega),
    interiorTent_boundary m hm,interiorTent_outside m hm,
    (1/(m:ℝ),1/(m:ℝ)),?_,?_,?_,?_,interiorTent_peak m (by omega)⟩
  · exact ⟨1,1,by norm_num⟩
  · exact (interior_sample m hm).1
  · exact (interior_sample m hm).1
  · exact (interior_sample m hm).2

end Equivariant
