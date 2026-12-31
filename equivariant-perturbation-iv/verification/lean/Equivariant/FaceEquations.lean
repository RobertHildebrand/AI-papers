import Equivariant.Geometry

/-! Finite families of face equations and the target theorem's precise statement.
`FiniteWitnessStatement` is a proposition to prove, not an axiom or a theorem.
Both implications are proved in `FiniteWitness.lean`, with the explicitly
stated convex-domain interval lemma as a hypothesis. -/
namespace Equivariant

inductive EdgeDirection where
  | horizontal | vertical | diagonal
  deriving DecidableEq

def edgeVector : EdgeDirection → Point
  | .horizontal => (1, 0)
  | .vertical => (0, 1)
  | .diagonal => (1, -1)

inductive GridFace where
  | vertex (i j : ℤ)
  | edge (i j : ℤ) (direction : EdgeDirection)
  | triangle (i j : ℤ) (positive : Bool)
  deriving DecidableEq

def GridFace.carrier (q : ℕ) : GridFace → Set Point
  | .vertex i j => {((i : ℝ) / q, (j : ℝ) / q)}
  | .edge i j d =>
    (fun t : ℝ => ((i : ℝ) / q, (j : ℝ) / q) + (t / q) • edgeVector d) ''
      Set.Icc 0 1
  | .triangle i j positive => Equivariant.triangle q i j positive

structure FaceTriple where
  first : GridFace
  second : GridFace
  third : GridFace

/-- Every face point participates in some feasible additive triple. -/
def FaceTriple.Valid (q : ℕ) (r : FaceTriple) : Prop :=
  (∀ x ∈ r.first.carrier q, ∃ y ∈ r.second.carrier q, x+y ∈ r.third.carrier q) ∧
  (∀ y ∈ r.second.carrier q, ∃ x ∈ r.first.carrier q, x+y ∈ r.third.carrier q) ∧
  (∀ z ∈ r.third.carrier q, ∃ x ∈ r.first.carrier q,
    ∃ y ∈ r.second.carrier q, x+y=z)

/-- A finite list of representative relations; periodicity imposes their
integer translates automatically. No minimal valid function is involved. -/
structure FaceSystem (q : ℕ) where
  count : ℕ
  relation : Fin count → FaceTriple
  valid : ∀ i, (relation i).Valid q

def FaceSystem.Solution {q : ℕ} (S : FaceSystem q) (u : Point → ℝ) : Prop :=
  Continuous u ∧ Periodic u ∧ (∀ x, OnGrid q x → u x = 0) ∧
  ∀ i, ∀ x ∈ (S.relation i).first.carrier q,
    ∀ y ∈ (S.relation i).second.carrier q,
      x+y ∈ (S.relation i).third.carrier q → u x + u y = u (x+y)

/-- Formalization target: the paper's general finite-witness theorem. -/
def FiniteWitnessStatement : Prop :=
  ∀ (q m : ℕ), 0 < q → 3 ≤ m → ∀ S : FaceSystem q,
    (∃ u, S.Solution u ∧ ∃ x, u x ≠ 0) ↔
    (∃ v, S.Solution v ∧ PiecewiseAffine (m*q) v ∧
      ∃ x, OnGrid (m*q) x ∧ v x ≠ 0)

/-- The easy direction needs no literature assumption. -/
theorem witness_implies_nonzero {q m : ℕ} (S : FaceSystem q)
    (h : ∃ v, S.Solution v ∧ PiecewiseAffine (m*q) v ∧
      ∃ x, OnGrid (m*q) x ∧ v x ≠ 0) :
    ∃ u, S.Solution u ∧ ∃ x, u x ≠ 0 := by
  rcases h with ⟨v, hv, _, x, _, hx⟩
  exact ⟨v, hv, x, hx⟩

end Equivariant
