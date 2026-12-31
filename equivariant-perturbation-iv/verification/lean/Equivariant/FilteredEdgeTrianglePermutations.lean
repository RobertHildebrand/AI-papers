import Equivariant.FilteredEdgeTriangleRelation
import Equivariant.FilteredTwoEdgePermutations

namespace Equivariant

/-- The sum-edge case follows by cyclic rotation, with the correct signed
profiles, and swapping the two inputs of the resulting relation. -/
theorem filtered_triangle_triangle_edge (interval : ConvexDomainIntervalLemma)
    (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (i j k l a b : ℤ) (o p : Bool) (d : EdgeDirection)
    (hv : (FaceTriple.mk (.triangle i j o) (.triangle k l p) (.edge a b d)).Valid q)
    (u v : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0)
    (H : FilteredData m q s u v)
    (hadd : ∀ x ∈ triangle q i j o, ∀ y ∈ triangle q k l p,
      x+y ∈ (GridFace.edge a b d).carrier q → u x+u y=u (x+y)) :
    ∀ x ∈ triangle q i j o, ∀ y ∈ triangle q k l p,
      x+y ∈ (GridFace.edge a b d).carrier q → v x+v y=v (x+y) := by
  obtain ⟨a',b',hneg⟩ := GridFace.negate_edge_indices a b d
  have hv' := hv.rotate q _
  change (FaceTriple.mk (.triangle k l p) (GridFace.edge a b d).negate (.triangle (-i) (-j) (!o))).Valid q at hv'
  rw [hneg] at hv'
  have hv'' := FaceTriple.Valid.swap q (.triangle k l p) (.edge a' b' d) (.triangle (-i) (-j) (!o)) hv'
  have he := (face_equation_rotate_iff q (.triangle i j o) (.triangle k l p) (.edge a b d) u u u).mp hadd
  rw [hneg] at he
  have he' : ∀ x ∈ (GridFace.edge a' b' d).carrier q, ∀ y ∈ triangle q k l p,
      x+y ∈ triangle q (-i) (-j) (!o) → -u (-x)+u y= -u (-(x+y)) := by
    intro x hx y hy hxy
    simpa only [add_comm] using he y hy x hx (by simpa only [add_comm,GridFace.negate,GridFace.carrier] using hxy)
  have hn := H.negative_reflection
  have hnew := filtered_edge_triangle_profiles interval m q hm hq s hs a' b' k l (-i) (-j) d p (!o) hv''
    (fun x => -u (-x)) u (fun x => -u (-x)) (fun x => -v (-x)) v (fun x => -v (-x))
    (by fun_prop) hu (by fun_prop) (zero_grid_negative_reflection q u hz) hz
    (zero_grid_negative_reflection q u hz) he' hn.edges (H.boundary k l p)
    (hn.boundary (-i) (-j) (!o)) (H.canonical k l p) (hn.canonical (-i) (-j) (!o))
  apply (face_equation_rotate_iff q (.triangle i j o) (.triangle k l p) (.edge a b d) v v v).mpr
  rw [hneg]
  intro y hy x hx hxy
  simpa only [add_comm] using hnew x hx y hy (by simpa only [add_comm,GridFace.negate,GridFace.carrier] using hxy)

theorem filtered_triangle_edge_triangle (interval : ConvexDomainIntervalLemma)
    (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (i j k l a b : ℤ) (o p : Bool) (d : EdgeDirection)
    (hv : (FaceTriple.mk (.triangle i j o) (.edge k l d) (.triangle a b p)).Valid q)
    (u v : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0)
    (H : FilteredData m q s u v)
    (hadd : ∀ x ∈ triangle q i j o, ∀ y ∈ (GridFace.edge k l d).carrier q,
      x+y ∈ triangle q a b p → u x+u y=u (x+y)) :
    ∀ x ∈ triangle q i j o, ∀ y ∈ (GridFace.edge k l d).carrier q,
      x+y ∈ triangle q a b p → v x+v y=v (x+y) := by
  have hv' := FaceTriple.Valid.swap q (.triangle i j o) (.edge k l d) (.triangle a b p) hv
  have he' : ∀ y ∈ (GridFace.edge k l d).carrier q, ∀ x ∈ triangle q i j o,
      y+x ∈ triangle q a b p → u y+u x=u (y+x) := by
    intro y hy x hx hxy
    simpa only [add_comm] using hadd x hx y hy (by simpa only [add_comm] using hxy)
  have he := filtered_edge_triangle_relation interval m q hm hq s hs k l i j a b d o p hv'
    u v hu hz he' H.edges (H.boundary i j o) (H.boundary a b p) (H.canonical i j o) (H.canonical a b p)
  intro x hx y hy hxy
  simpa only [add_comm] using he y hy x hx (by simpa only [add_comm] using hxy)

end Equivariant
