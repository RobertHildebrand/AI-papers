import Minkowski.Subdivision
import Minkowski.NonSimplex
open scoped Pointwise
namespace Minkowski
variable {ι : Type*} [Fintype ι] {P : Set (Set (Vec ι))}

/-- Each cell has an H-description by planes carrying cells of
codimension one. Opposite inequalities are allowed for smaller faces. -/
def FacetPresentation (P : Set (Set (Vec ι))) :=
  ∀ C ∈ P, ∃ S : Finset (Vec ι × ℝ),
    (∀ x, x ∈ C ↔ ∀ q ∈ S, lin q.1 x ≤ q.2) ∧
    ∀ q ∈ S, ∃ B ∈ P, adim B + 1 = Fintype.card ι ∧ ∀ x ∈ B, lin q.1 x = q.2

namespace ComplexData
variable (D : ComplexData P)
include D
omit [Fintype ι] in theorem span_vertices {B : Set (Vec ι)} (hB : B ∈ P) (v : Vec ι) :
    Submodule.span ℝ (B - B) ≤ Submodule.span ℝ ((fun w => w-v) '' (B ∩ vertices P)) := by
  let L := Submodule.span ℝ ((fun w => w-v) '' (B ∩ vertices P))
  have aux (x : Vec ι) (h : Hull (B ∩ vertices P) x) : x-v ∈ L := by
    induction h with
    | base p => exact Submodule.subset_span ⟨_,p,rfl⟩
    | @combine x y t _ _ _ _ a b =>
      have eq : mix x y t - v = (x-v) + t • ((y-v)-(x-v)) := by
        funext i; simp [mix]; ring
      rw [eq]
      exact L.add_mem a (L.smul_mem _ (L.sub_mem b a))
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  simpa using L.sub_mem (aux x (D.hull _ hB x hx)) (aux y (D.hull _ hB y hy))

theorem geometry (A : FacetPresentation P) : Geometry P := by
  refine ⟨D.convex,D.face,D.carrier,D.realized,?_⟩
  intro C hC y out
  obtain ⟨S,desc,cuts⟩ := A C hC
  rw [desc] at out
  push Not at out
  obtain ⟨q,hq,gt⟩ := out
  obtain ⟨B,hB,dim,tight⟩ := cuts q hq
  obtain ⟨v,hv,vv⟩ := D.hasVertex _ hB
  have nz : ∃ w, lin q.1 w ≠ 0 := ⟨y-v,by rw [lin_sub,tight _ hv]; linarith⟩
  have le : Submodule.span ℝ (B - B) ≤ kernel q.1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,z,hz,rfl⟩
    exact (lin_sub _ _ _).trans (by rw [tight _ hx,tight _ hz,sub_self])
  have eq : Submodule.span ℝ (B - B) = kernel q.1 := by
    by_contra ne
    have l := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le ne)
    have u := kernel_lt nz
    unfold adim at dim
    omega
  refine ⟨q.1,v,⟨vv,B,hB,hv,fun x hx => (tight x hx).trans (tight v hv).symm,?_⟩,?_,?_⟩
  · intro x hx
    apply D.span_vertices hB v
    rw [eq]
    exact hx
  · intro x hx
    rw [tight _ hv]
    exact (desc x).mp hx q hq
  · rwa [tight _ hv]

variable [LinearOrder ι]
theorem classify (A : FacetPresentation P) (U : UnitEdges P) :
    AddClosed P ↔ ∃ E : Set (Pair ι), Matching E ∧ P = ProductGrid E :=
  classification (D.frame U) (D.geometry A)

theorem projection (A : FacetPresentation P) (U : UnitEdges P) :
    GroupProperty P ↔ SingleProjections P :=
  full_projection_test (D.frame U) (D.geometry A) D.finiteFaces

theorem low (A : FacetPresentation P) (U : UnitEdges P) (S : SumFacets P)
    (dim : 0 < Fintype.card ι) : LowTest P ↔ GroupProperty P :=
  dimension_test (D.frame U) (D.geometry A) S dim
end ComplexData
end Minkowski
