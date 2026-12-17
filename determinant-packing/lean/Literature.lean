import Base
open MeasureTheory Delta Set Matrix
open scoped Topology
noncomputable section
namespace Radial
variable {n : ℕ}

/- External inputs for Theorem 3. Each is a proposition that must be supplied
by the caller. The intended κ is the volume of the Euclidean unit ball.
Bibliography keys refer to references.tex. -/
def dualSet (S : Set (V n)) : Set (V n) := {v | ∀ d ∈ S, |d ⬝ᵥ v| ≤ 1}

/-- Symmetric Blaschke–Santaló inequality [san], including finiteness of the polar. -/
def UpperProduct (n : ℕ) (κ : ℝ) :=
  ∀ S : Set (V n), IsCompact S → Convex ℝ S → (∀ d ∈ S, -d ∈ S) →
    0 < volume.real S → volume (dualSet S) ≠ ⊤ ∧
    volume.real S * volume.real (dualSet S) ≤ κ^2

/-- Bludov et al. [blu, Corollary 19], symmetric case. -/
def BodyVolume (n : ℕ) (κ : ℝ) :=
  ∀ S : Set (V n), IsCompact S → Convex ℝ S → (∀ d ∈ S, -d ∈ S) →
    S ∈ 𝓝 0 → ∀ d : ℝ, 0 ≤ d → (∀ B : Sq n, (∀ i, B i ∈ S) → |B.det| ≤ d) →
    volume.real S ≤ κ*d

/-- Symmetric lower volume product with a specified constant. -/
def LowerProduct (n : ℕ) (M : ℝ) :=
  ∀ S : Set (V n), IsCompact S → Convex ℝ S → (∀ d ∈ S, -d ∈ S) →
    S ∈ 𝓝 0 → M ≤ volume.real S * volume.real (dualSet S)

/-- Kuperberg [kup], independent of the stronger Mahler input. -/
abbrev Kuperberg (n : ℕ) (κ : ℝ) := LowerProduct n (2^n*κ^2 / (2*n).choose n)

/-- Symmetric Mahler lower bound [mahler], used only on its own branch. -/
abbrev Mahler (n : ℕ) := LowerProduct n (4^n / n.factorial)
end Radial
