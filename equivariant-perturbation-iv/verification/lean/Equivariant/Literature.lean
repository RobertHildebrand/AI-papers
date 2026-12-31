import Mathlib

/-! Explicit literature assumptions. These are propositions, not axioms.

Basu--Hildebrand--Köppe, Equivariant Perturbation III,
Corollary 2.14 (continuous convex-domain interval lemma).
https://arxiv.org/pdf/1403.4628

The formulation below records a common linear functional on the three
slices. Constants may differ between the three functions. In finite
real dimension this is the usual common-gradient formulation.
No result in this module asserts that the literature hypothesis is proved.
-/
namespace Equivariant

abbrev Space (k : ℕ) := Fin k → ℝ

def firstProjection {k : ℕ} (Ω : Set (Space k × Space k)) : Set (Space k) :=
  Prod.fst '' Ω

def secondProjection {k : ℕ} (Ω : Set (Space k × Space k)) : Set (Space k) :=
  Prod.snd '' Ω

def sumProjection {k : ℕ} (Ω : Set (Space k × Space k)) : Set (Space k) :=
  (fun p => p.1 + p.2) '' Ω

def AffineWith {k : ℕ} (a : Space k → ℝ) (S : Set (Space k))
    (g : Space k →ₗ[ℝ] ℝ) : Prop :=
  ∃ c : ℝ, ∀ x ∈ S, a x = g x + c

/-- Exact directional hypothesis used by the geometric reduction.
The subspace condition spells out `(L × L) + Ω ⊆ affineSpan ℝ Ω`.
The anchor is in the relative (intrinsic) interior. -/
def ConvexDomainIntervalLemma : Prop :=
  ∀ (k : ℕ) (a b c : Space k → ℝ) (Ω : Set (Space k × Space k)),
    Continuous a → Continuous b → Continuous c → Convex ℝ Ω →
    (∀ p ∈ Ω, a p.1 + b p.2 = c (p.1 + p.2)) →
    ∀ (L : Submodule ℝ (Space k)),
    (∀ p ∈ Ω, ∀ v ∈ L, ∀ w ∈ L,
      (p.1 + v, p.2 + w) ∈ affineSpan ℝ Ω) →
    ∀ p₀ ∈ intrinsicInterior ℝ Ω,
    ∃ g : Space k →ₗ[ℝ] ℝ,
      AffineWith a {x ∈ firstProjection Ω | x - p₀.1 ∈ L} g ∧
      AffineWith b {y ∈ secondProjection Ω | y - p₀.2 ∈ L} g ∧
      AffineWith c {z ∈ sumProjection Ω | z - (p₀.1 + p₀.2) ∈ L} g

end Equivariant
