import Equivariant.OriginalGroupTransfer
import Equivariant.GeometricPresentationLiterature

namespace Equivariant

/-- The necessity direction of the paper's cited Gomory--Johnson theorem,
including integer periodicity. This is a fourth, explicit literature
premise at the ORIGINAL-group interface, not a project axiom. The three
premises of the quotient/profile core remain unchanged. -/
def OriginalMinimalityNecessity : Prop :=
  ∀ (f : Point), ¬OnGrid 1 f → ∀ (u : Point → ℝ),
    OriginalMinimal torusProjection f u → Periodic u ∧ MinimalProfile f u

lemma minimalProfile_of_pullback {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) (hφ : Function.Surjective φ) (f : G) (π : H → ℝ)
    (hp : MinimalProfile f (π ∘ φ)) : MinimalProfile (φ f) π := by
  refine ⟨⟨?_,hp.1.2.1,?_⟩,?_⟩
  · simpa only [Function.comp_apply,map_zero] using hp.1.1
  · intro x y
    obtain ⟨a,rfl⟩ := hφ x
    obtain ⟨b,rfl⟩ := hφ y
    simpa only [Function.comp_apply,map_add] using hp.1.2.2 a b
  · intro x
    obtain ⟨a,rfl⟩ := hφ x
    simpa only [Function.comp_apply,map_sub] using hp.2 a

/-- The quotient map of the actual original grid, not an abstract finite group. -/
def originalGridProjection (r : ℕ) : gridSubgroup r →+ gridTorus r where
  toFun x := gridElement r x x.property
  map_zero' := by apply Subtype.ext; exact map_zero torusProjection
  map_add' := by intro x y; apply Subtype.ext; exact map_add torusProjection (x:Point) (y:Point)

lemma originalGridProjection_surjective (r : ℕ) : Function.Surjective (originalGridProjection r) := by
  intro t
  obtain ⟨x,hx,he⟩ := t.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

/-- The original-grid feasibility condition is exactly sum congruent to f
modulo Z^2. No periodicity of an original-grid competitor is built in. -/
lemma originalGridProjection_eq_iff (r : ℕ) (x y : gridSubgroup r) :
    originalGridProjection r x=originalGridProjection r y ↔ OnGrid 1 ((x:Point)-(y:Point)) := by
  rw [←torusProjection_eq_iff]
  exact Subtype.ext_iff

/-- Original-group form of the paper's main theorem. Competitors on the
plane and on the actual refined grid are arbitrary nonnegative functions.
The published minimality characterization is explicit, and quotient
transfer (including competitor periodicity) is proved, not assumed. -/
theorem manuscript_main
    (interval : ConvexDomainIntervalLemma)
    (extension : StandardTriangulationExtension)
    (geometry : FiniteAdditiveFacePresentation)
    (minimality : OriginalMinimalityNecessity)
    (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (f : Point) (hf : OnGrid q f) (hfnoninteger : ¬OnGrid 1 f)
    (u : Point → ℝ) (hu : OriginalMinimal torusProjection f u)
    (hPL : PiecewiseAffine q u) :
    (OriginalFacet torusProjection f u ↔ MidpointExtreme (OriginalValid torusProjection f) u) ∧
    (MidpointExtreme (OriginalValid torusProjection f) u ↔
      MidpointExtreme
        (OriginalValid (originalGridProjection (m*q)) ⟨f,grid_refine (by omega) hf⟩)
        (fun x : gridSubgroup (m*q) => u x)) := by
  obtain ⟨hp,hprofile⟩ := minimality f hfnoninteger u hu
  obtain ⟨π,hπ⟩ := periodic_iff_torus_profile u |>.mp hp
  have hπprofile : MinimalProfile (torusProjection f) π :=
    minimalProfile_of_pullback torusProjection torusProjection_surjective f π (by rw [hπ]; exact hprofile)
  have hn : ∀ t, 0 ≤ π t := by
    intro t
    obtain ⟨x,rfl⟩ := torusProjection_surjective t
    have he := congrFun hπ x
    change π (torusProjection x)=u x at he
    rw [he]
    exact hu.1.1 x
  have hcore := main_equivalence_from_literature interval extension geometry q m hq hm f hf π hn hπprofile
    (by rw [hπ]; exact hPL)
  have hfacet := original_facet_iff torusProjection torusProjection_surjective f π hπprofile
  have hext := original_extreme_iff torusProjection torusProjection_surjective f π hπprofile
  rw [hπ] at hfacet hext
  have hgridprofile := minimalProfile_comp (gridTorus (m*q)).subtype
    (gridElement (m*q) f (grid_refine (by omega) hf)) π hπprofile
  have hgrid := original_extreme_iff (originalGridProjection (m*q))
    (originalGridProjection_surjective (m*q)) ⟨f,grid_refine (by omega) hf⟩
    (π ∘ (gridTorus (m*q)).subtype) hgridprofile
  have hrestriction : (π ∘ (gridTorus (m*q)).subtype) ∘ originalGridProjection (m*q)=
      (fun x : gridSubgroup (m*q) => u x) := by
    funext x
    exact congrFun hπ x
  rw [hrestriction] at hgrid
  exact ⟨hfacet.trans (hcore.1.trans hext.symm),hext.trans (hcore.2.trans hgrid.symm)⟩

end Equivariant
