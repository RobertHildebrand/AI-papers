import Equivariant.InterpolationApplication
import Equivariant.AdditiveFaceCover

namespace Equivariant

/-- The manuscript's three-way conclusion from concrete additive-face
cover data and two explicitly named published analytical/interpolation
premises. No finite-witness or functional-presentation axiom is used. -/
theorem main_equivalence_from_cover (interval : ConvexDomainIntervalLemma)
    (extension : StandardTriangulationExtension)
    (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m) (f : Point) (hf : OnGrid q f)
    (π : PlaneTorus → ℝ) (hnonneg : ∀ x, 0 ≤ π x)
    (hπ : MinimalProfile (torusProjection f) π)
    (hPL : PiecewiseAffine q (π ∘ torusProjection))
    (S : FaceSystem q) (hcover : S.AdditiveFaceCover (π ∘ torusProjection)) :
    (GroupFacet (torusProjection f) π ↔ MidpointExtreme (GroupValid (torusProjection f)) π) ∧
    (MidpointExtreme (GroupValid (torusProjection f)) π ↔
      MidpointExtreme (GroupValid (gridElement (m*q) f (grid_refine (by omega) hf)))
        (π ∘ (gridTorus (m*q)).subtype)) :=
  facet_extreme_finite_equivalence interval extension q m hq hm f hf π hnonneg hπ hPL S hcover.exact

end Equivariant
