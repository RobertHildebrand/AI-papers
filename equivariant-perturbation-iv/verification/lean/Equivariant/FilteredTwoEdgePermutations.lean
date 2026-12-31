import Equivariant.FilteredTwoEdgeRelation
import Equivariant.FilteredData
import Equivariant.FacePermutation
import Equivariant.GridArithmetic

namespace Equivariant

lemma GridFace.negate_edge_indices (i j : ℤ) (d : EdgeDirection) :
    ∃ k l : ℤ, (GridFace.edge i j d).negate=.edge k l d := by
  cases d
  · exact ⟨-i-1,-j,rfl⟩
  · exact ⟨-i,-j-1,rfl⟩
  · exact ⟨-i-1,-j+1,rfl⟩

lemma zero_grid_negative_reflection (q : ℕ) (u : Point → ℝ)
    (hz : ∀ x, OnGrid q x → u x=0) : ∀ x, OnGrid q x → -u (-x)=0 := by
  intro x hx
  rw [hz (-x) hx.neg,neg_zero]

/-- Triangle-first two-edge relations are preserved by the same filter;
the rotated proof uses three profiles rather than assuming oddness. -/
theorem filtered_triangle_edge_edge (m q : ℕ) (hq : 0 < q) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (i j k l a b : ℤ) (o : Bool) (d e : EdgeDirection)
    (hde : d ≠ e)
    (hv : (FaceTriple.mk (.triangle i j o) (.edge k l d) (.edge a b e)).Valid q)
    (u v : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0)
    (H : FilteredData m q s u v)
    (hadd : ∀ x ∈ triangle q i j o, ∀ y ∈ (GridFace.edge k l d).carrier q,
      x+y ∈ (GridFace.edge a b e).carrier q → u x+u y=u (x+y)) :
    ∀ x ∈ triangle q i j o, ∀ y ∈ (GridFace.edge k l d).carrier q,
      x+y ∈ (GridFace.edge a b e).carrier q → v x+v y=v (x+y) := by
  obtain ⟨a',b',hneg⟩ := GridFace.negate_edge_indices a b e
  have hv' := hv.rotate q _
  change (FaceTriple.mk (.edge k l d) (GridFace.edge a b e).negate (.triangle (-i) (-j) (!o))).Valid q at hv'
  rw [hneg] at hv'
  have he := (face_equation_rotate_iff q (.triangle i j o) (.edge k l d) (.edge a b e) u u u).mp hadd
  rw [hneg] at he
  have hn := H.negative_reflection
  have hnew := filtered_two_edge_profiles m q hq s hs k l a' b' (-i) (-j) d e hde (!o) hv'
    u (fun x => -u (-x)) (fun x => -u (-x)) v (fun x => -v (-x)) (fun x => -v (-x))
    hz (zero_grid_negative_reflection q u hz) he H.edges hn.edges
    (hn.boundary (-i) (-j) (!o)) (hn.canonical (-i) (-j) (!o))
  apply (face_equation_rotate_iff q (.triangle i j o) (.edge k l d) (.edge a b e) v v v).mpr
  rw [hneg]
  exact hnew

theorem filtered_edge_triangle_edge (m q : ℕ) (hq : 0 < q) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (i j k l a b : ℤ) (d e : EdgeDirection) (o : Bool)
    (hde : d ≠ e)
    (hv : (FaceTriple.mk (.edge i j d) (.triangle k l o) (.edge a b e)).Valid q)
    (u v : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0) (H : FilteredData m q s u v)
    (hadd : ∀ x ∈ (GridFace.edge i j d).carrier q, ∀ y ∈ triangle q k l o,
      x+y ∈ (GridFace.edge a b e).carrier q → u x+u y=u (x+y)) :
    ∀ x ∈ (GridFace.edge i j d).carrier q, ∀ y ∈ triangle q k l o,
      x+y ∈ (GridFace.edge a b e).carrier q → v x+v y=v (x+y) := by
  have hv' := FaceTriple.Valid.swap q (.edge i j d) (.triangle k l o) (.edge a b e) hv
  have hadd' : ∀ y ∈ triangle q k l o, ∀ x ∈ (GridFace.edge i j d).carrier q,
      y+x ∈ (GridFace.edge a b e).carrier q → u y+u x=u (y+x) := by
    intro y hy x hx hxy
    simpa only [add_comm] using hadd x hx y hy (by simpa only [add_comm] using hxy)
  have he := filtered_triangle_edge_edge m q hq s hs k l i j a b o d e hde hv' u v hz H hadd'
  intro x hx y hy hxy
  simpa only [add_comm] using he y hy x hx (by simpa only [add_comm] using hxy)

end Equivariant
