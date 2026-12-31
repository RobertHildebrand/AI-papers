import Equivariant.FiniteWitness
import Equivariant.FacetApplication

namespace Equivariant

/-- The finite-witness hypothesis of the earlier application is now
discharged by the proved theorem. Only the published interval lemma and
exact presentation of the additive faces remain external premises. -/
theorem finite_extreme_implies_facet_from_interval
    (interval : ConvexDomainIntervalLemma)
    (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (f : Point) (hf : OnGrid q f)
    (π : PlaneTorus → ℝ) (hnonneg : ∀ x, 0 ≤ π x)
    (hπ : MinimalProfile (torusProjection f) π)
    (hPL : PiecewiseAffine q (π ∘ torusProjection))
    (S : FaceSystem q) (hpresentation : S.ExactAdditivityPresentation (π ∘ torusProjection))
    (hext : MidpointExtreme (GroupValid (gridElement (m*q) f (grid_refine (by omega) hf)))
      (π ∘ (gridTorus (m*q)).subtype)) : GroupFacet (torusProjection f) π :=
  finite_extreme_implies_facet (finite_witness interval) q m hq hm f hf π hnonneg hπ hPL S hpresentation hext

end Equivariant
