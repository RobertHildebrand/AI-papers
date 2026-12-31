import Equivariant.CanonicalSourceFaces
import Equivariant.CanonicalComponents
import Equivariant.EdgeDirectionCases

namespace Equivariant

def FaceCanonical (q : ℕ) (u : Point → ℝ) : GridFace → Prop
  | .triangle i j b => HasCanonicalVertex (u ∘ trianglePoint q i j b)
  | _ => True

/-- Every triangle in a relation without a vertex has a canonical
formula in its fixed coordinates. All possible face orders are covered. -/
theorem nonvertex_faces_canonical (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (I J K : GridFace)
    (hI : I.kind ≠ .vertex) (hJ : J.kind ≠ .vertex) (hK : K.kind ≠ .vertex)
    (hv : (FaceTriple.mk I J K).Valid q) (u : Point → ℝ) (hu : Continuous u)
    (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → u x+u y=u (x+y)) :
    FaceCanonical q u I ∧ FaceCanonical q u J ∧ FaceCanonical q u K := by
  cases I with
  | vertex i j => exact False.elim (hI rfl)
  | edge i j d =>
    cases J with
    | vertex k l => exact False.elim (hJ rfl)
    | edge k l e =>
      cases K with
      | vertex a b => exact False.elim (hK rfl)
      | edge a b f => exact ⟨trivial,trivial,trivial⟩
      | triangle a b o =>
        exact ⟨trivial,trivial,two_edge_profiles_canonical_vertex q hq i j k l a b d e
          (valid_two_edge_triangle_distinct q hq i j k l a b d e o hv) o hv u u u hz hz hadd⟩
    | triangle k l p =>
      cases K with
      | vertex a b => exact False.elim (hK rfl)
      | edge a b e =>
        exact ⟨trivial,edge_triangle_edge_canonical_vertex q hq i j k l a b d e p
          (valid_edge_triangle_edge_distinct q hq i j k l a b d e p hv) hv u hz hadd,trivial⟩
      | triangle a b o =>
        obtain ⟨_,hr⟩ := edge_triangle_relation_iff interval q hq i j k l a b d p o hv u hu hz
        obtain ⟨_,hJ',hK',_⟩ := hr.mp hadd
        exact ⟨trivial,grid_fibers_canonical_vertex q hq k l p d u hz hJ',
          grid_fibers_canonical_vertex q hq a b o d u hz hK'⟩
  | triangle i j o =>
    cases J with
    | vertex k l => exact False.elim (hJ rfl)
    | edge k l d =>
      cases K with
      | vertex a b => exact False.elim (hK rfl)
      | edge a b e =>
        exact ⟨triangle_edge_edge_canonical_vertex q hq i j k l a b o d e
          (valid_triangle_edge_edge_distinct q hq i j k l a b d e o hv) hv u hz hadd,trivial,trivial⟩
      | triangle a b p =>
        obtain ⟨_,hr⟩ := triangle_edge_triangle_relation_iff interval q hq i j k l a b o p d hv u hu hz
        obtain ⟨_,hI',hK',_⟩ := hr.mp hadd
        exact ⟨grid_fibers_canonical_vertex q hq i j o d u hz hI',trivial,
          grid_fibers_canonical_vertex q hq a b p d u hz hK'⟩
    | triangle k l p =>
      cases K with
      | vertex a b => exact False.elim (hK rfl)
      | edge a b d =>
        obtain ⟨_,hr⟩ := triangle_triangle_edge_relation_iff interval q hq i j k l a b o p d hv u hu hz
        obtain ⟨_,hI',hJ',_⟩ := hr.mp hadd
        exact ⟨grid_fibers_canonical_vertex q hq i j o d u hz hI',
          grid_fibers_canonical_vertex q hq k l p d u hz hJ',trivial⟩
      | triangle a b r =>
        obtain ⟨hI',hJ',hK'⟩ := three_triangle_relation_zero interval q hq i j k l a b o p r hv u hu hz hadd
        exact ⟨zero_triangle_canonical_vertex q i j o u hI',zero_triangle_canonical_vertex q k l p u hJ',
          zero_triangle_canonical_vertex q a b r u hK'⟩

theorem constrained_triangle_canonical (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (S : FaceSystem q) (u : Point → ℝ) (hu : S.Solution u)
    (i : TriangleIndex) (hi : ConstrainedTriangle S i) : TriangleCanonical q u i := by
  obtain ⟨k,hI,hJ,hK,hi⟩ := hi
  obtain ⟨hcI,hcJ,hcK⟩ := nonvertex_faces_canonical interval q hq _ _ _ hI hJ hK
    (S.valid k) u hu.1 hu.2.2.1 (hu.2.2.2 k)
  rcases hi with hi | hi | hi
  · simpa only [hi,triangleFace,FaceCanonical,TriangleCanonical] using hcI
  · simpa only [hi,triangleFace,FaceCanonical,TriangleCanonical] using hcJ
  · simpa only [hi,triangleFace,FaceCanonical,TriangleCanonical] using hcK

/-- If every component meets a constrained triangle, every triangle has
an available canonical formula. This discharges the global reconstruction
hypothesis; components avoiding all constraints are handled by free tents. -/
theorem all_components_canonical (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (S : FaceSystem q) (u : Point → ℝ) (hu : S.Solution u)
    (hmarked : ∀ i, ∃ j, Relation.EqvGen (TriangleAdjacency S) i j ∧ ConstrainedTriangle S j) :
    ∀ i, TriangleCanonical q u i := by
  intro i
  obtain ⟨j,hij,hj⟩ := hmarked i
  exact (component_triangle_canonical_iff q hq S u hu i j hij).mpr
    (constrained_triangle_canonical interval q hq S u hu j hj)

end Equivariant
