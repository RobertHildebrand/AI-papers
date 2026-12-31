import Equivariant.MainFromCover

namespace Equivariant

/-- Explicit literature boundary for the standard triangulation. This is
the packaged consequence of BHK III (arXiv:1403.4628), Lemmas 3.5, 3.12,
4.4(i), and the periodic representative discussion after Lemma 3.12 and
in Example 4.6. It is a hypothesis, not a theorem proved here or an axiom.

The statement includes validity of every selected triple through FaceSystem:
all three projections are full grid faces. It requires both periodicity and
subadditivity; arbitrary piecewise-affine zero sets would not suffice.
Finiteness is of representatives, not of the whole additive locus. -/
def FiniteAdditiveFacePresentation : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (π : Point → ℝ),
    PiecewiseAffine q π → Periodic π → SubadditiveProfile π →
    ∃ S : FaceSystem q, S.AdditiveFaceCover π

/-- The main equivalence relative to three explicit literature results.
No face system or cover is required from the caller: the geometric premise
provides it. Reconstruction and finite detection remain proved in Lean. -/
theorem main_equivalence_from_literature
    (interval : ConvexDomainIntervalLemma)
    (extension : StandardTriangulationExtension)
    (geometry : FiniteAdditiveFacePresentation)
    (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m) (f : Point) (hf : OnGrid q f)
    (π : PlaneTorus → ℝ) (hnonneg : ∀ x, 0 ≤ π x)
    (hπ : MinimalProfile (torusProjection f) π)
    (hPL : PiecewiseAffine q (π ∘ torusProjection)) :
    (GroupFacet (torusProjection f) π ↔ MidpointExtreme (GroupValid (torusProjection f)) π) ∧
    (MidpointExtreme (GroupValid (torusProjection f)) π ↔
      MidpointExtreme (GroupValid (gridElement (m*q) f (grid_refine (by omega) hf)))
        (π ∘ (gridTorus (m*q)).subtype)) := by
  have hp := minimalProfile_comp torusProjection f π hπ
  obtain ⟨S,hcover⟩ := geometry q hq _ hPL (torus_pullback_periodic π) hp.1.2.2
  exact main_equivalence_from_cover interval extension q m hq hm f hf π hnonneg hπ hPL S hcover

end Equivariant
