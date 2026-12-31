import Equivariant.VertexTriangleIdentifications
import Equivariant.FilteredPeriodicity
import Equivariant.FreeComponents

namespace Equivariant

def TriangleCanonical (q : ℕ) (u : Point → ℝ) (n : TriangleIndex) : Prop :=
  HasCanonicalVertex (u ∘ trianglePoint q n.1.1 n.1.2 n.2)

lemma vertex_first_canonical_iff (q : ℕ) (hq : 0 < q) (I : GridFace) (i j : TriangleIndex)
    (hI : I.kind=.vertex) (hv : (FaceTriple.mk I (triangleFace i) (triangleFace j)).Valid q)
    (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ I.carrier q, ∀ y ∈ (triangleFace i).carrier q,
      x+y ∈ (triangleFace j).carrier q → u x+u y=u (x+y)) :
    TriangleCanonical q u i ↔ TriangleCanonical q u j := by
  obtain ⟨a,b,rfl⟩ := (kind_vertex_iff I).mp hI
  obtain ⟨g,hg,hmap,he⟩ := vertex_triangle_first_identification q a b i.1.1 i.1.2 j.1.1 j.1.2 i.2 j.2 hv u hz hadd
  exact canonical_vertex_signed_iff q hq _ _ _ _ _ _ g hg hmap u he

lemma vertex_sum_canonical_iff (q : ℕ) (hq : 0 < q) (i j : TriangleIndex) (K : GridFace)
    (hK : K.kind=.vertex) (hv : (FaceTriple.mk (triangleFace i) (triangleFace j) K).Valid q)
    (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ (triangleFace i).carrier q, ∀ y ∈ (triangleFace j).carrier q,
      x+y ∈ K.carrier q → u x+u y=u (x+y)) : TriangleCanonical q u i ↔ TriangleCanonical q u j := by
  obtain ⟨a,b,rfl⟩ := (kind_vertex_iff K).mp hK
  obtain ⟨g,hg,hmap,he⟩ := vertex_triangle_sum_identification q i.1.1 i.1.2 j.1.1 j.1.2 a b i.2 j.2 hv u hz hadd
  exact canonical_vertex_signed_iff q hq _ _ _ _ _ _ g hg hmap u he

lemma shifted_triangle_canonical_iff (q : ℕ) (hq : 0 < q) (n : TriangleIndex)
    (k l : ℤ) (u : Point → ℝ) (hu : Periodic u) :
    TriangleCanonical q u n ↔ TriangleCanonical q u (shiftTriangleIndex q k l n) := by
  have he : u ∘ trianglePoint q (shiftTriangleIndex q k l n).1.1
      (shiftTriangleIndex q k l n).1.2 (shiftTriangleIndex q k l n).2=
      u ∘ trianglePoint q n.1.1 n.1.2 n.2 := by
    funext x
    simp only [Function.comp_apply,trianglePoint_integer_translate q hq]
    exact hu _ k l
  unfold TriangleCanonical
  rw [he]

lemma adjacent_triangle_canonical_iff (q : ℕ) (hq : 0 < q) (S : FaceSystem q)
    (u : Point → ℝ) (hu : S.Solution u) (i j : TriangleIndex)
    (hij : TriangleAdjacency S i j) : TriangleCanonical q u i ↔ TriangleCanonical q u j := by
  rcases hij with ⟨k,l,rfl⟩ | ⟨k,h⟩
  · exact shifted_triangle_canonical_iff q hq i k l u hu.2.1
  rcases h with ⟨hI,hJ,hK⟩ | ⟨hJ,hI,hK⟩ | ⟨hK,hI,hJ⟩
  · apply vertex_first_canonical_iff q hq (S.relation k).first i j hI
    · simpa only [←hJ,←hK] using S.valid k
    · exact hu.2.2.1
    · simpa only [←hJ,←hK] using hu.2.2.2 k
  · have hs := FaceTriple.Valid.swap q _ _ _ (S.valid k)
    apply vertex_first_canonical_iff q hq (S.relation k).second i j hJ
    · simpa only [←hI,←hK] using hs
    · exact hu.2.2.1
    · intro x hx y hy hxy
      rw [←hI] at hy
      rw [←hK] at hxy
      simpa only [add_comm] using hu.2.2.2 k y hy x hx (by simpa only [add_comm] using hxy)
  · apply vertex_sum_canonical_iff q hq i j (S.relation k).third hK
    · simpa only [←hI,←hJ] using S.valid k
    · exact hu.2.2.1
    · simpa only [←hI,←hJ] using hu.2.2.2 k

/-- One canonical triangle makes the whole undirected component canonical. -/
theorem component_triangle_canonical_iff (q : ℕ) (hq : 0 < q) (S : FaceSystem q)
    (u : Point → ℝ) (hu : S.Solution u) (i j : TriangleIndex)
    (hij : Relation.EqvGen (TriangleAdjacency S) i j) :
    TriangleCanonical q u i ↔ TriangleCanonical q u j := by
  induction hij with
  | rel i j h => exact adjacent_triangle_canonical_iff q hq S u hu i j h
  | refl i => rfl
  | symm i j h ih => exact ih.symm
  | trans i j k h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

end Equivariant
