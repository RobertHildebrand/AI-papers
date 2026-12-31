import Equivariant.BoundaryReconstruction

namespace Equivariant

/-- The mesh cells contained in a domain carry affine restrictions, and the
function is continuous on that domain. This is local piecewise linearity. -/
def PiecewiseAffineOn (r : ℕ) (K : Set Point) (u : Point → ℝ) : Prop :=
  ContinuousOn u K ∧ ∀ (i j : ℤ) (positive : Bool),
    triangle r i j positive ⊆ K → ∃ a b c : ℝ,
      ∀ x ∈ triangle r i j positive, u x = a*x.1 + b*x.2 + c

lemma standardTriangle_coords {x : Point} (hx : x ∈ standardTriangle) :
    x.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.2 ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨⟨hx.1, by linarith [hx.2.1, hx.2.2]⟩,
    ⟨hx.2.1, by linarith [hx.1, hx.2.2]⟩⟩

/-- An elementary oriented interval lying in [0,1] belongs to one of the
natural-number-indexed mesh intervals used by GridAffine. -/
lemma oriented_interval_cell (m : ℕ) (hm : 0 < m) (i : ℤ) (positive : Bool)
    (h0 : (i : ℝ)/m ∈ Set.Icc (0 : ℝ) 1)
    (h1 : ((i : ℝ)+(if positive then 1 else -1))/m ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : ℕ, k < m ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((i : ℝ)+(if positive then 1 else -1)*t)/m ∈
        Set.Icc ((k : ℝ)/m) (((k : ℝ)+1)/m) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  cases positive
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    have hi : (1 : ℝ) ≤ i := by
      have := (le_div_iff₀ hp).mp h1.1
      linarith
    have him : (i : ℝ) ≤ m := by
      have := (div_le_iff₀ hp).mp h0.2
      linarith
    have hiZ : 0 ≤ i-1 := by exact_mod_cast (show (0 : ℝ) ≤ (i:ℝ)-1 by linarith)
    have hiM : i-1 < (m : ℤ) := by exact_mod_cast (show (i:ℝ)-1 < m by linarith)
    have hc : (((i-1).toNat : ℕ) : ℝ) = (i:ℝ)-1 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hiZ, Int.cast_sub, Int.cast_one]
    refine ⟨(i-1).toNat, ?_, ?_⟩
    · omega
    · intro t ht
      rw [hc]
      constructor
      · apply (div_le_div_iff_of_pos_right hp).mpr
        linarith [ht.2]
      · apply (div_le_div_iff_of_pos_right hp).mpr
        linarith [ht.1]
  · simp only [↓reduceIte] at h1 ⊢
    have hi : (0 : ℝ) ≤ i := by
      have := (le_div_iff₀ hp).mp h0.1
      linarith
    have him : (i : ℝ)+1 ≤ m := by
      have := (div_le_iff₀ hp).mp h1.2
      linarith
    have hiZ : 0 ≤ i := by exact_mod_cast hi
    have hiM : i < (m : ℤ) := by exact_mod_cast (show (i:ℝ) < m by linarith)
    have hc : ((i.toNat : ℕ) : ℝ) = (i:ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hiZ]
    refine ⟨i.toNat, ?_, ?_⟩
    · omega
    · intro t ht
      rw [hc]
      constructor
      · apply (div_le_div_iff_of_pos_right hp).mpr
        linarith [ht.1]
      · apply (div_le_div_iff_of_pos_right hp).mpr
        linarith [ht.2]

/-- Every refined triangle contained in T fits into a single mesh rectangle
with indices in {0,...,m-1}. This handles both triangle orientations. -/
theorem refined_triangle_rectangle (m : ℕ) (hm : 0 < m) (i j : ℤ)
    (positive : Bool) (hsub : triangle m i j positive ⊆ standardTriangle) :
    ∃ k l : ℕ, k < m ∧ l < m ∧ ∀ x ∈ triangle m i j positive,
      x.1 ∈ Set.Icc ((k : ℝ)/m) (((k : ℝ)+1)/m) ∧
      x.2 ∈ Set.Icc ((l : ℝ)/m) (((l : ℝ)+1)/m) := by
  have hbase : ((i : ℝ)/m, (j : ℝ)/m) ∈ standardTriangle := by
    apply hsub
    refine ⟨(0,0), by norm_num [standardTriangle], ?_⟩
    simp
  have hfirst : (((i : ℝ)+(if positive then 1 else -1))/m, (j : ℝ)/m)
      ∈ standardTriangle := by
    apply hsub
    refine ⟨(1,0), by norm_num [standardTriangle], ?_⟩
    simp
  have hsecond : ((i : ℝ)/m, ((j : ℝ)+(if positive then 1 else -1))/m)
      ∈ standardTriangle := by
    apply hsub
    refine ⟨(0,1), by norm_num [standardTriangle], ?_⟩
    simp
  obtain ⟨k,hk,hkcell⟩ := oriented_interval_cell m hm i positive
    (standardTriangle_coords hbase).1 (standardTriangle_coords hfirst).1
  obtain ⟨l,hl,hlcell⟩ := oriented_interval_cell m hm j positive
    (standardTriangle_coords hbase).2 (standardTriangle_coords hsecond).2
  refine ⟨k,l,hk,hl,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨hkcell y.1 (standardTriangle_coords hy).1,
    hlcell y.2 (standardTriangle_coords hy).2⟩

/-- Canonical reconstruction preserves the actual refined triangular mesh,
not merely a rectangular subdivision. -/
theorem fromBoundary_piecewiseAffineOn (m : ℕ) (hm : 0 < m) (a b : ℝ → ℝ)
    (ha : ContinuousOn a (Set.Icc 0 1)) (hb : ContinuousOn b (Set.Icc 0 1))
    (hga : GridAffine m a) (hgb : GridAffine m b) :
    PiecewiseAffineOn m standardTriangle (fromBoundary a b) := by
  refine ⟨fromBoundary_continuousOn a b ha hb, ?_⟩
  intro i j positive hsub
  obtain ⟨k,l,hk,hl,hrect⟩ := refined_triangle_rectangle m hm i j positive hsub
  obtain ⟨α,β,γ,h⟩ := fromBoundary_affine_rectangle m a b hga hgb k l hk hl
  exact ⟨α,β,γ,fun x hx => h x (hrect x hx).1 (hrect x hx).2⟩

end Equivariant
