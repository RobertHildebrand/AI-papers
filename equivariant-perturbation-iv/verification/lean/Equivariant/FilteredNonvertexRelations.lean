import Equivariant.FilteredEdgeTrianglePermutations
import Equivariant.FilteredThreeEdges
import Equivariant.FilteredZeroTriangles
import Equivariant.EdgeDirectionCases

namespace Equivariant

/-- All valid face equations with no vertex are preserved, in every
argument order. The only external theorem parameter is the interval lemma. -/
theorem filtered_nonvertex_relation (interval : ConvexDomainIntervalLemma)
    (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (I J K : GridFace) (hI : I.kind ≠ .vertex) (hJ : J.kind ≠ .vertex) (hK : K.kind ≠ .vertex)
    (hv : (FaceTriple.mk I J K).Valid q) (u v : Point → ℝ) (hu : Continuous u)
    (hz : ∀ x, OnGrid q x → u x=0) (H : FilteredData m q s u v)
    (hadd : ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → u x+u y=u (x+y)) :
    ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → v x+v y=v (x+y) := by
  cases I with
  | vertex i j => exact False.elim (hI rfl)
  | edge i j d =>
    cases J with
    | vertex k l => exact False.elim (hJ rfl)
    | edge k l e =>
      cases K with
      | vertex a b => exact False.elim (hK rfl)
      | edge a b f =>
        rcases valid_three_edge_directions q hq i j k l a b d e f hv with ⟨rfl,rfl⟩ | ⟨hde,hdf,hef⟩
        · exact filtered_parallel_edges interval m q hq s hs i j k l a b _ hv u v hu hz H.edges hadd
        · exact filtered_distinct_edges m q hq s hs i j k l a b d e f hde hdf hef hv u v H.edges hadd
      | triangle a b o =>
        exact filtered_two_edge_relation m q hq s hs i j k l a b d e
          (valid_two_edge_triangle_distinct q hq i j k l a b d e o hv) o hv u v hz hadd H.edges
          (H.boundary a b o) (H.canonical a b o)
    | triangle k l p =>
      cases K with
      | vertex a b => exact False.elim (hK rfl)
      | edge a b e =>
        exact filtered_edge_triangle_edge m q hq s hs i j k l a b d e p
          (valid_edge_triangle_edge_distinct q hq i j k l a b d e p hv) hv u v hz H hadd
      | triangle a b o =>
        exact filtered_edge_triangle_relation interval m q hm hq s hs i j k l a b d p o hv u v hu hz hadd
          H.edges (H.boundary k l p) (H.boundary a b o) (H.canonical k l p) (H.canonical a b o)
  | triangle i j o =>
    cases J with
    | vertex k l => exact False.elim (hJ rfl)
    | edge k l d =>
      cases K with
      | vertex a b => exact False.elim (hK rfl)
      | edge a b e =>
        exact filtered_triangle_edge_edge m q hq s hs i j k l a b o d e
          (valid_triangle_edge_edge_distinct q hq i j k l a b d e o hv) hv u v hz H hadd
      | triangle a b p =>
        exact filtered_triangle_edge_triangle interval m q hm hq s hs i j k l a b o p d hv u v hu hz H hadd
    | triangle k l p =>
      cases K with
      | vertex a b => exact False.elim (hK rfl)
      | edge a b d =>
        exact filtered_triangle_triangle_edge interval m q hm hq s hs i j k l a b o p d hv u v hu hz H hadd
      | triangle a b r =>
        exact filtered_three_triangles interval m q hq s hs i j k l a b o p r hv u v hu hz H hadd

end Equivariant
