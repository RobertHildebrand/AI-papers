import Equivariant.ZeroEdgeConstraints
import Equivariant.FreeComponents

namespace Equivariant

def FaceZero (q : ℕ) (I : GridFace) (u : Point → ℝ) : Prop := ∀ x ∈ I.carrier q, u x=0

lemma vertex_face_zero (q : ℕ) (I : GridFace) (hI : I.kind=.vertex)
    (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0) : FaceZero q I u := by
  obtain ⟨i,j,rfl⟩ := (kind_vertex_iff I).mp hI
  intro x hx
  have he := Set.mem_singleton_iff.mp hx
  exact hz x ⟨i,j,he⟩

lemma vertex_first_zero_iff (q : ℕ) (I J K : GridFace)
    (hI : I.kind=.vertex) (hv : (FaceTriple.mk I J K).Valid q)
    (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → u x+u y=u (x+y)) :
    FaceZero q J u ↔ FaceZero q K u := by
  have hi := vertex_face_zero q I hI u hz
  constructor
  · intro hj z hz
    obtain ⟨x,hx,y,hy,he⟩ := hv.2.2 z hz
    have h := hadd x hx y hy (he ▸ hz)
    rw [hi x hx,hj y hy,he] at h
    linarith
  · intro hk y hy
    obtain ⟨x,hx,hxy⟩ := hv.2.1 y hy
    have h := hadd x hx y hy hxy
    rw [hi x hx,hk (x+y) hxy] at h
    linarith

lemma vertex_sum_zero_iff (q : ℕ) (I J K : GridFace)
    (hK : K.kind=.vertex) (hv : (FaceTriple.mk I J K).Valid q)
    (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → u x+u y=u (x+y)) :
    FaceZero q I u ↔ FaceZero q J u := by
  have hk := vertex_face_zero q K hK u hz
  constructor
  · intro hi y hy
    obtain ⟨x,hx,hxy⟩ := hv.2.1 y hy
    have h := hadd x hx y hy hxy
    rw [hi x hx,hk (x+y) hxy] at h
    linarith
  · intro hj x hx
    obtain ⟨y,hy,hxy⟩ := hv.1 x hx
    have h := hadd x hx y hy hxy
    rw [hj y hy,hk (x+y) hxy] at h
    linarith

lemma shifted_triangle_zero_iff (q : ℕ) (hq : 0 < q) (i : TriangleIndex)
    (k l : ℤ) (u : Point → ℝ) (hu : Periodic u) :
    FaceZero q (triangleFace i) u ↔ FaceZero q (triangleFace (shiftTriangleIndex q k l i)) u := by
  have hinv : shiftTriangleIndex q (-k) (-l) (shiftTriangleIndex q k l i)=i := by
    rcases i with ⟨⟨a,b⟩,c⟩
    simp [shiftTriangleIndex]
  constructor
  · intro hi x hx
    have ht := triangle_integer_translate q hq (-k) (-l) (shiftTriangleIndex q k l i) hx
    rw [hinv] at ht
    have h := hi _ ht
    rwa [hu] at h
  · intro hj x hx
    have h := hj _ (triangle_integer_translate q hq k l i hx)
    rwa [hu] at h

lemma adjacent_triangle_zero_iff (q : ℕ) (hq : 0 < q) (S : FaceSystem q)
    (u : Point → ℝ) (hu : S.Solution u) (i j : TriangleIndex)
    (hij : TriangleAdjacency S i j) : FaceZero q (triangleFace i) u ↔ FaceZero q (triangleFace j) u := by
  rcases hij with ⟨k,l,rfl⟩ | ⟨k,h⟩
  · exact shifted_triangle_zero_iff q hq i k l u hu.2.1
  rcases h with ⟨hI,hJ,hK⟩ | ⟨hJ,hI,hK⟩ | ⟨hK,hI,hJ⟩
  · have he := vertex_first_zero_iff q _ _ _ hI (S.valid k) u hu.2.2.1 (hu.2.2.2 k)
    rwa [hJ,hK] at he
  · have hs := FaceTriple.Valid.swap q _ _ _ (S.valid k)
    have hadd : ∀ x ∈ (S.relation k).second.carrier q,
        ∀ y ∈ (S.relation k).first.carrier q, x+y ∈ (S.relation k).third.carrier q → u x+u y=u (x+y) := by
      intro x hx y hy hxy
      simpa only [add_comm] using hu.2.2.2 k y hy x hx (by simpa only [add_comm] using hxy)
    have he := vertex_first_zero_iff q _ _ _ hJ hs u hu.2.2.1 hadd
    rwa [hI,hK] at he
  · have he := vertex_sum_zero_iff q _ _ _ hK (S.valid k) u hu.2.2.1 (hu.2.2.2 k)
    rwa [hI,hJ] at he

lemma component_triangle_zero_iff (q : ℕ) (hq : 0 < q) (S : FaceSystem q)
    (u : Point → ℝ) (hu : S.Solution u) (i j : TriangleIndex)
    (hij : Relation.EqvGen (TriangleAdjacency S) i j) :
    FaceZero q (triangleFace i) u ↔ FaceZero q (triangleFace j) u := by
  induction hij with
  | rel i j h => exact adjacent_triangle_zero_iff q hq S u hu i j h
  | refl i => rfl
  | symm i j h ih => exact ih.symm
  | trans i j k h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

lemma constrained_triangle_zero (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (S : FaceSystem q) (u : Point → ℝ)
    (hu : S.Solution u) (hedge : ZeroCoarseEdges q u) (i : TriangleIndex)
    (hi : ConstrainedTriangle S i) : FaceZero q (triangleFace i) u := by
  obtain ⟨k,hI,hJ,hK,hi⟩ := hi
  obtain ⟨hzI,hzJ,hzK⟩ := nonvertex_relation_zero interval q hq _ _ _ hI hJ hK
    (S.valid k) u hu.1 hu.2.2.1 hedge (hu.2.2.2 k)
  rcases hi with hi | hi | hi
  · simpa only [FaceZero,hi] using hzI
  · simpa only [FaceZero,hi] using hzJ
  · simpa only [FaceZero,hi] using hzK

/-- The entire zero-edge branch of the finite-witness theorem, starting
from an arbitrary nonzero solution of the original face system. The graph
component is shown to be free, then the checked periodic tent is applied. -/
theorem zero_edge_finite_witness (interval : ConvexDomainIntervalLemma)
    (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m) (S : FaceSystem q)
    (u : Point → ℝ) (hu : S.Solution u) (hedge : ZeroCoarseEdges q u)
    (hnonzero : ∃ x, u x ≠ 0) :
    ∃ v : Point → ℝ, S.Solution v ∧ PiecewiseAffine (m*q) v ∧
      ∃ z, OnGrid (m*q) z ∧ v z ≠ 0 := by
  obtain ⟨x,hx⟩ := hnonzero
  obtain ⟨i,j,b,htri⟩ := triangle_cover q hq x
  let root : TriangleIndex := ((i,j),b)
  apply unmarked_component_witness q m hq hm S root
  intro n hn hmark
  have hnzero := constrained_triangle_zero interval q hq S u hu hedge n hmark
  have hrzero := (component_triangle_zero_iff q hq S u hu root n hn).mpr hnzero
  exact hx (hrzero x htri)

end Equivariant
