import Equivariant.InterpolationUniqueness
import Equivariant.VerifiedFacetApplication

namespace Equivariant

/-- External interpolation boundary: standard nodal interpolation extends
minimal finite-grid profiles to continuous minimal profiles on P_r.
This is a corollary of the standard triangulation construction and BHK III,
Theorem 4.5 (arXiv:1403.4628, pp. 20--21). It is a proposition supplied as
a hypothesis, NOT an axiom or a theorem proved in this project. -/
def StandardTriangulationExtension : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (f : Point) (hf : OnGrid r f) (φ : gridTorus r → ℝ),
    MinimalProfile (gridElement r f hf) φ →
    ∃ Ψ : PlaneTorus → ℝ, (∀ x, 0 ≤ Ψ x) ∧ MinimalProfile (torusProjection f) Ψ ∧
      PiecewiseAffine r (Ψ ∘ torusProjection) ∧ Ψ ∘ (gridTorus r).subtype=φ

/-- Only minimal-profile extension is assumed from interpolation. Linear
midpoint preservation and the implication for extremality are proved from
vertex uniqueness, not added as further literature hypotheses. -/
theorem extreme_implies_finite_extreme (extension : StandardTriangulationExtension)
    (r : ℕ) (hr : 0 < r) (f : Point) (hf : OnGrid r f) (π : PlaneTorus → ℝ)
    (hπ : MinimalProfile (torusProjection f) π)
    (hPL : PiecewiseAffine r (π ∘ torusProjection))
    (hext : MidpointExtreme (GroupValid (torusProjection f)) π) :
    MidpointExtreme (GroupValid (gridElement r f hf)) (π ∘ (gridTorus r).subtype) := by
  intro a b ha hb hmid
  have hfinite : MinimalProfile (gridElement r f hf) (π ∘ (gridTorus r).subtype) :=
    minimalProfile_comp (gridTorus r).subtype _ π hπ
  obtain ⟨hap,hbp⟩ := valid_midpoint_minimalProfiles _ _ a b hfinite ha hb hmid
  obtain ⟨A,hAn,hAp,hAPL,hA⟩ := extension r hr f hf a hap
  obtain ⟨B,hBn,hBp,hBPL,hB⟩ := extension r hr f hf b hbp
  have hplane : (fun x => A (torusProjection x)+B (torusProjection x))=
      (fun x => π (torusProjection x)+π (torusProjection x)) := by
    apply piecewiseAffine_eq_of_grid_eq r hr _ _ (hAPL.add hBPL) (hPL.add hPL)
    intro x hx
    have ha' := congrFun hA (gridElement r x hx)
    have hb' := congrFun hB (gridElement r x hx)
    have he := congrFun hmid (gridElement r x hx)
    change A (torusProjection x)=a (gridElement r x hx) at ha'
    change B (torusProjection x)=b (gridElement r x hx) at hb'
    change a (gridElement r x hx)+b (gridElement r x hx)=π (torusProjection x)+π (torusProjection x) at he
    change A (torusProjection x)+B (torusProjection x)=π (torusProjection x)+π (torusProjection x)
    rw [ha',hb']
    exact he
  have hAB : A+B=π+π := by
    funext t
    obtain ⟨x,rfl⟩ := torusProjection_surjective t
    exact congrFun hplane x
  obtain ⟨hAπ,hBπ⟩ := hext A B (minimalProfile_groupMinimal _ A hAn hAp).1
    (minimalProfile_groupMinimal _ B hBn hBp).1 hAB
  exact ⟨hA.symm.trans (congrArg (fun F => F ∘ (gridTorus r).subtype) hAπ),
    hB.symm.trans (congrArg (fun F => F ∘ (gridTorus r).subtype) hBπ)⟩

/-- The three-way conclusion of the manuscript, with all external
boundaries visible: interval lemma, minimal interpolation, and the exact
finite additive-face presentation. The finite-witness theorem is proved. -/
theorem facet_extreme_finite_equivalence (interval : ConvexDomainIntervalLemma)
    (extension : StandardTriangulationExtension)
    (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m) (f : Point) (hf : OnGrid q f)
    (π : PlaneTorus → ℝ) (hnonneg : ∀ x, 0 ≤ π x)
    (hπ : MinimalProfile (torusProjection f) π)
    (hPL : PiecewiseAffine q (π ∘ torusProjection))
    (S : FaceSystem q) (hpresentation : S.ExactAdditivityPresentation (π ∘ torusProjection)) :
    (GroupFacet (torusProjection f) π ↔ MidpointExtreme (GroupValid (torusProjection f)) π) ∧
    (MidpointExtreme (GroupValid (torusProjection f)) π ↔
      MidpointExtreme (GroupValid (gridElement (m*q) f (grid_refine (by omega) hf)))
        (π ∘ (gridTorus (m*q)).subtype)) := by
  have hEF := extreme_implies_finite_extreme extension (m*q) (Nat.mul_pos (by omega) hq) f
    (grid_refine (by omega) hf) π hπ (hPL.refine hq (by omega))
  have hFA := finite_extreme_implies_facet_from_interval interval q m hq hm f hf π hnonneg hπ hPL S hpresentation
  exact ⟨⟨groupFacet_extreme _ π,fun he => hFA (hEF he)⟩,
    ⟨hEF,fun he => groupFacet_extreme _ π (hFA he)⟩⟩

end Equivariant
