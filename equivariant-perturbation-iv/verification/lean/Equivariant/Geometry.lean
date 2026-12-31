import Mathlib

/-! Concrete coordinates for the triangulation. No polyhedral-library dependency.
Definitions mirror the draft; no reconstruction theorem is assumed or asserted. -/
namespace Equivariant

abbrev Point := ℝ × ℝ

def standardTriangle : Set Point :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

def OnGrid (q : ℕ) (x : Point) : Prop :=
  ∃ i j : ℤ, x = ((i : ℝ) / q, (j : ℝ) / q)

/-- The two orientations, with base vertex indexed in units of 1/q. -/
def triangle (q : ℕ) (i j : ℤ) (positive : Bool) : Set Point :=
  (fun x : Point =>
    (((i : ℝ) + (if positive then 1 else -1) * x.1) / q,
     ((j : ℝ) + (if positive then 1 else -1) * x.2) / q)) '' standardTriangle

def PiecewiseAffine (q : ℕ) (u : Point → ℝ) : Prop :=
  Continuous u ∧ ∀ (i j : ℤ) (positive : Bool), ∃ a b c : ℝ,
    ∀ x ∈ triangle q i j positive, u x = a * x.1 + b * x.2 + c

def Periodic (u : Point → ℝ) : Prop :=
  ∀ (x : Point) (i j : ℤ), u (x + ((i : ℝ), (j : ℝ))) = u x

/-- The normalized interior grid point used for the free-triangle witness. -/
theorem interior_sample (m : ℕ) (hm : 3 ≤ m) :
    0 < (1 / (m : ℝ)) ∧ 1 / (m : ℝ) + 1 / (m : ℝ) < 1 := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  constructor
  · positivity
  · have h : (2 : ℝ) / m < 1 := (div_lt_one hp).mpr (by linarith)
    linarith [show (2 : ℝ) / m = 1 / m + 1 / m by ring]

/-- Spatial and value multipliers compose with the same product. -/
theorem signed_transport_composition
    (u v w : Point → ℝ) (J : Set Point) (K : Set Point)
    (s t : ℝ) (d e : Point)
    (hmap : ∀ x ∈ J, s • x + d ∈ K)
    (hu : ∀ x ∈ J, v (s • x + d) = s * u x)
    (hv : ∀ y ∈ K, w (t • y + e) = t * v y) :
    ∀ x ∈ J, w ((t*s) • x + (t • d + e)) = (t*s) * u x := by
  intro x hx
  have he : (t*s) • x + (t • d + e) = t • (s • x + d) + e := by
    simp only [smul_add, mul_smul]
    abel
  rw [he, hv _ (hmap x hx), hu x hx]
  ring

end Equivariant
