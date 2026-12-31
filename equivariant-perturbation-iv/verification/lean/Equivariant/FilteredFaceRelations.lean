import Equivariant.FilteredVertexRelations
import Equivariant.EdgeTrianglePermutations
import Equivariant.FilteredNonvertexRelations

namespace Equivariant

/-- Exhaustive preservation of every original valid face equation. -/
theorem filtered_face_relation (interval : ConvexDomainIntervalLemma)
    (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (I J K : GridFace) (hv : (FaceTriple.mk I J K).Valid q)
    (u v : Point → ℝ) (hu : Continuous u) (H : FilteredData m q s u v)
    (hzu : ∀ x, OnGrid q x → u x=0) (hzv : ∀ x, OnGrid q x → v x=0)
    (hcanon : ∀ i j b, HasCanonicalVertex (u ∘ trianglePoint q i j b))
    (hadd : ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → u x+u y=u (x+y)) :
    ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → v x+v y=v (x+y) := by
  by_cases hI : I.kind=.vertex
  · obtain ⟨a,b,rfl⟩ := (kind_vertex_iff I).mp hI
    exact filtered_vertex_first m q hq s hs a b J K hv u v H hzu hzv hcanon hadd
  by_cases hJ : J.kind=.vertex
  · obtain ⟨a,b,rfl⟩ := (kind_vertex_iff J).mp hJ
    have he := filtered_vertex_first m q hq s hs a b I K (FaceTriple.Valid.swap q _ _ _ hv)
      u v H hzu hzv hcanon ((face_equation_swap_iff q I (.vertex a b) K u u u).mp hadd)
    exact (face_equation_swap_iff q I (.vertex a b) K v v v).mpr he
  by_cases hK : K.kind=.vertex
  · obtain ⟨a,b,rfl⟩ := (kind_vertex_iff K).mp hK
    exact filtered_vertex_sum m q hq s hs I J a b hv u v H hzu hzv hcanon hadd
  · exact filtered_nonvertex_relation interval m q hm hq s hs I J K hI hJ hK hv u v hu hzu H hadd

/-- A periodic reconstructed function satisfying the checked filter
conditions is a solution of the original face system. -/
theorem filtered_face_system_solution (interval : ConvexDomainIntervalLemma)
    (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (S : FaceSystem q) (u v : Point → ℝ) (hu : S.Solution u)
    (hv : Continuous v) (hp : Periodic v) (hz : ∀ x, OnGrid q x → v x=0)
    (H : FilteredData m q s u v)
    (hcanon : ∀ i j b, HasCanonicalVertex (u ∘ trianglePoint q i j b)) : S.Solution v := by
  refine ⟨hv,hp,hz,?_⟩
  intro k
  exact filtered_face_relation interval m q hm hq s hs _ _ _ (S.valid k) u v hu.1 H hu.2.2.1 hz hcanon (hu.2.2.2 k)

end Equivariant
