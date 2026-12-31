import Equivariant.TwoEdgeCanonicalVertex
import Equivariant.FilteredTwoEdgePermutations
import Equivariant.FilteredZeroTriangles
import Equivariant.FiberCanonical
import Equivariant.EdgeTrianglePermutations

namespace Equivariant

lemma canonical_vertex_mul_iff (c : ℝ) (hc : c ≠ 0) (u : Point → ℝ) :
    HasCanonicalVertex (fun x => c*u x) ↔ HasCanonicalVertex u := by
  unfold HasCanonicalVertex
  exact or_congr (canonical_origin_mul_iff c hc u)
    (or_congr (canonical_right_mul_iff c hc u) (canonical_top_mul_iff c hc u))

lemma negative_reflection_canonical_iff (q : ℕ) (i j : ℤ) (b : Bool) (u : Point → ℝ) :
    HasCanonicalVertex ((fun x => -u (-x)) ∘ trianglePoint q (-i) (-j) (!b)) ↔
      HasCanonicalVertex (u ∘ trianglePoint q i j b) := by
  have he : (fun x => -u (-x)) ∘ trianglePoint q (-i) (-j) (!b)=
      (fun x => (-1)*(u ∘ trianglePoint q i j b) x) := by
    funext x
    simp only [Function.comp_apply,←trianglePoint_negate,neg_neg,neg_one_mul]
  rw [he]
  exact canonical_vertex_mul_iff (-1) (by norm_num) _

lemma grid_fibers_canonical_vertex (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool)
    (d : EdgeDirection) (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0)
    (hf : ParallelFibers d (triangle q i j b) u) : HasCanonicalVertex (u ∘ trianglePoint q i j b) := by
  have hc := ((grid_triangle_fibers_canonical q hq i j b d u hz).mp hf).1
  cases d
  · exact Or.inl hc
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)

lemma zero_triangle_canonical_vertex (q : ℕ) (i j : ℤ) (b : Bool) (u : Point → ℝ)
    (hz : ∀ x ∈ triangle q i j b, u x=0) : HasCanonicalVertex (u ∘ trianglePoint q i j b) :=
  canonical_vertex_of_zero (fun x hx => hz _ (trianglePoint_mem q i j b x hx))

theorem triangle_edge_edge_canonical_vertex (q : ℕ) (hq : 0 < q)
    (i j k l a b : ℤ) (o : Bool) (d e : EdgeDirection) (hde : d ≠ e)
    (hv : (FaceTriple.mk (.triangle i j o) (.edge k l d) (.edge a b e)).Valid q)
    (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ triangle q i j o, ∀ y ∈ (GridFace.edge k l d).carrier q,
      x+y ∈ (GridFace.edge a b e).carrier q → u x+u y=u (x+y)) :
    HasCanonicalVertex (u ∘ trianglePoint q i j o) := by
  obtain ⟨a',b',hneg⟩ := GridFace.negate_edge_indices a b e
  have hv' := hv.rotate q _
  change (FaceTriple.mk (.edge k l d) (GridFace.edge a b e).negate (.triangle (-i) (-j) (!o))).Valid q at hv'
  rw [hneg] at hv'
  have he := (face_equation_rotate_iff q (.triangle i j o) (.edge k l d) (.edge a b e) u u u).mp hadd
  rw [hneg] at he
  have hc := two_edge_profiles_canonical_vertex q hq k l a' b' (-i) (-j) d e hde (!o) hv'
    u (fun x => -u (-x)) (fun x => -u (-x)) hz (zero_grid_negative_reflection q u hz) he
  exact (negative_reflection_canonical_iff q i j o u).mp hc

theorem edge_triangle_edge_canonical_vertex (q : ℕ) (hq : 0 < q)
    (i j k l a b : ℤ) (d e : EdgeDirection) (o : Bool) (hde : d ≠ e)
    (hv : (FaceTriple.mk (.edge i j d) (.triangle k l o) (.edge a b e)).Valid q)
    (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ (GridFace.edge i j d).carrier q, ∀ y ∈ triangle q k l o,
      x+y ∈ (GridFace.edge a b e).carrier q → u x+u y=u (x+y)) :
    HasCanonicalVertex (u ∘ trianglePoint q k l o) := by
  apply triangle_edge_edge_canonical_vertex q hq k l i j a b o d e hde
    (FaceTriple.Valid.swap q _ _ _ hv) u hz
  exact (face_equation_swap_iff q (.edge i j d) (.triangle k l o) (.edge a b e) u u u).mp hadd

end Equivariant
