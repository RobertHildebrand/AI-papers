import Equivariant.ProfileRestriction
import Equivariant.CoordinateRegularity
import Equivariant.FaceEquations
import Equivariant.TriangulationTransport

namespace Equivariant

/-- The remaining geometric interface: the chosen finite face equations
encode exactly the reference function's additive pairs for periodic u.
This is a proposition to establish from the additive-face decomposition,
not an axiom and not a claim that this decomposition is already verified. -/
def FaceSystem.ExactAdditivityPresentation {q : ℕ} (S : FaceSystem q)
    (π : Point → ℝ) : Prop :=
  ∀ u : Point → ℝ, ∀ _ : Periodic u,
    (∀ i, ∀ x ∈ (S.relation i).first.carrier q,
      ∀ y ∈ (S.relation i).second.carrier q,
        x+y ∈ (S.relation i).third.carrier q → u x+u y=u (x+y)) ↔
    (∀ x y, π x+π y=π (x+y) → u x+u y=u (x+y))

/-- The difficult application implication, conditional on the structural
finite-witness theorem and the exact geometric face presentation.
All analytic regularity, finite-group reasoning, and the facet criterion
used after those two interfaces are proved in this project. -/
theorem finite_extreme_implies_facet
    (finiteWitness : FiniteWitnessStatement)
    (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (f : Point) (hf : OnGrid q f)
    (π : PlaneTorus → ℝ) (hnonneg : ∀ x, 0 ≤ π x)
    (hπ : MinimalProfile (torusProjection f) π)
    (hPL : PiecewiseAffine q (π ∘ torusProjection))
    (S : FaceSystem q) (hpresentation : S.ExactAdditivityPresentation (π ∘ torusProjection))
    (hext : MidpointExtreme (GroupValid (gridElement (m*q) f (grid_refine (by omega) hf)))
      (π ∘ (gridTorus (m*q)).subtype)) :
    GroupFacet (torusProjection f) π := by
  apply (groupFacet_iff_additivity_rigidity _ π hnonneg hπ).mpr
  intro ψ hψnonneg hψ hE
  let u : Point → ℝ := fun x => ψ (torusProjection x)-π (torusProjection x)
  have hπplane := minimalProfile_comp torusProjection f π hπ
  have hψplane := minimalProfile_comp torusProjection f ψ hψ
  have hEplane : ∀ x y, (π ∘ torusProjection) x+(π ∘ torusProjection) y=
      (π ∘ torusProjection) (x+y) →
      (ψ ∘ torusProjection) x+(ψ ∘ torusProjection) y=(ψ ∘ torusProjection) (x+y) := by
    intro x y hxy
    simpa only [Function.comp_apply,map_add] using
      hE (torusProjection x) (torusProjection y) (by simpa only [Function.comp_apply,map_add] using hxy)
  have hadd : ∀ x y, π (torusProjection x)+π (torusProjection y)=π (torusProjection (x+y)) →
      u x+u y=u (x+y) := by
    intro x y hxy
    have he := hEplane x y hxy
    dsimp only [Function.comp_apply] at he
    dsimp only [u]
    linarith
  have hperiod : Periodic u := by
    intro x i j
    have ha := torus_pullback_periodic ψ x i j
    have hb := torus_pullback_periodic π x i j
    exact congrArg₂ (fun a b : ℝ => a-b) ha hb
  have hu0 : u 0=0 := by simp [u,hψ.1.1,hπ.1.1,map_zero]
  have huf : u f=0 := by simp only [u,hψ.1.2.1,hπ.1.2.1,sub_self]
  have hr : 0 < m*q := Nat.mul_pos (by omega) hq
  have hfine : OnGrid (m*q) f := grid_refine (by omega) hf
  have hzero := finite_extreme_grid_zero (m*q) hr f hfine π hπ hext u hperiod hu0 huf hadd
  obtain ⟨K,hK⟩ := additive_competitor_lipschitz q hq (π ∘ torusProjection)
    (ψ ∘ torusProjection) hPL hπplane.1.1 hψplane.1.1
    (fun x => hψnonneg _) hψplane.1.2.2 hEplane
  have hcont : Continuous u := hK.continuous.sub hPL.1
  have hsol : S.Solution u := ⟨hcont,hperiod,
    fun x hx => hzero x (grid_refine (by omega) hx),(hpresentation u hperiod).mpr hadd⟩
  have hu : ∀ x, u x=0 := by
    intro x
    by_contra hx
    obtain ⟨v,hv,_,z,hz,hvz⟩ := (finiteWitness q m hq hm S).mp ⟨u,hsol,x,hx⟩
    have hvadd := (hpresentation v hv.2.1).mp hv.2.2.2
    have hv0 : v 0=0 := hv.2.2.1 0 ⟨0,0,by ext <;> simp⟩
    have hvf := hv.2.2.1 f hf
    exact hvz (finite_extreme_grid_zero (m*q) hr f hfine π hπ hext
      v hv.2.1 hv0 hvf hvadd z hz)
  funext t
  obtain ⟨x,rfl⟩ := torusProjection_surjective t
  exact sub_eq_zero.mp (hu x)

end Equivariant
