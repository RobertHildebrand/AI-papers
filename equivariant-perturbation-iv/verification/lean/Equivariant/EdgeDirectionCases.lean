import Equivariant.FaceClassification

namespace Equivariant

lemma valid_three_edge_directions (q : ℕ) (hq : 0 < q) (i j k l a b : ℤ)
    (d e f : EdgeDirection)
    (hv : (FaceTriple.mk (.edge i j d) (.edge k l e) (.edge a b f)).Valid q) :
    (d=e ∧ e=f) ∨ (d ≠ e ∧ d ≠ f ∧ e ≠ f) := by
  have hd := valid_parallel_rule q hq (.edge i j d) (.edge k l e) (.edge a b f) hv d
  have he := valid_parallel_rule q hq (.edge i j d) (.edge k l e) (.edge a b f) hv e
  cases d <;> cases e <;> cases f <;> simp_all [ParallelRule,edgeKind,GridFace.kind]

lemma valid_two_edge_triangle_distinct (q : ℕ) (hq : 0 < q) (i j k l a b : ℤ)
    (d e : EdgeDirection) (o : Bool)
    (hv : (FaceTriple.mk (.edge i j d) (.edge k l e) (.triangle a b o)).Valid q) : d ≠ e := by
  intro he
  subst e
  have h := valid_parallel_rule q hq (.edge i j d) (.edge k l d) (.triangle a b o) hv d
  cases d <;> simp_all [ParallelRule,edgeKind,GridFace.kind]

lemma valid_edge_triangle_edge_distinct (q : ℕ) (hq : 0 < q) (i j k l a b : ℤ)
    (d e : EdgeDirection) (o : Bool)
    (hv : (FaceTriple.mk (.edge i j d) (.triangle k l o) (.edge a b e)).Valid q) : d ≠ e := by
  intro he
  subst e
  have h := valid_parallel_rule q hq (.edge i j d) (.triangle k l o) (.edge a b d) hv d
  cases d <;> simp_all [ParallelRule,edgeKind,GridFace.kind]

lemma valid_triangle_edge_edge_distinct (q : ℕ) (hq : 0 < q) (i j k l a b : ℤ)
    (d e : EdgeDirection) (o : Bool)
    (hv : (FaceTriple.mk (.triangle i j o) (.edge k l d) (.edge a b e)).Valid q) : d ≠ e := by
  intro he
  subst e
  have h := valid_parallel_rule q hq (.triangle i j o) (.edge k l d) (.edge a b d) hv d
  cases d <;> simp_all [ParallelRule,edgeKind,GridFace.kind]

end Equivariant
