import Equivariant.EdgeGeometry
import Equivariant.TriangleInteriors
import Equivariant.PeriodicComponentTent

namespace Equivariant

lemma edgePoint_scaled (q : ℕ) (hq : 0 < q) (i j : ℤ) (d : EdgeDirection) (t : ℝ) :
    (q:ℝ) • edgePoint q i j d t=((i:ℝ),(j:ℝ))+t • edgeVector d := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  ext <;> simp [edgePoint,smul_add,smul_smul] <;> field_simp <;> ring

/-- Every coarse edge lies on the boundary of a coarse triangle, with its
index and orientation computed from the edge's primitive direction. -/
theorem edge_on_triangle_frontier (q : ℕ) (hq : 0 < q) (i j : ℤ) (d : EdgeDirection) :
    ∃ n : TriangleIndex, (GridFace.edge i j d).carrier q ⊆ frontier (indexedTriangle q n) := by
  have hpoint (t : ℝ) :
      (q:ℝ)*(edgePoint q i j d t).1=i+t*(edgeVector d).1 ∧
      (q:ℝ)*(edgePoint q i j d t).2=j+t*(edgeVector d).2 := by
    have he := edgePoint_scaled q hq i j d t
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  cases d
  · refine ⟨((i,j),true),?_⟩
    rintro x ⟨t,ht,rfl⟩
    change edgePoint q i j .horizontal t ∈ frontier (triangle q i j true)
    obtain ⟨h1,h2⟩ := hpoint t
    simp [edgeVector] at h1 h2
    rw [frontier]
    constructor
    · apply subset_closure
      rw [triangle_positive_iff q hq]
      exact ⟨by linarith [ht.1],by linarith,by nlinarith [ht.2]⟩
    · intro hx
      rw [triangle_interior_positive q hq] at hx
      have he := hx.2.1
      linarith
  · refine ⟨((i,j),true),?_⟩
    rintro x ⟨t,ht,rfl⟩
    change edgePoint q i j .vertical t ∈ frontier (triangle q i j true)
    obtain ⟨h1,h2⟩ := hpoint t
    simp [edgeVector] at h1 h2
    rw [frontier]
    constructor
    · apply subset_closure
      rw [triangle_positive_iff q hq]
      exact ⟨by linarith,by linarith [ht.1],by nlinarith [ht.2]⟩
    · intro hx
      rw [triangle_interior_positive q hq] at hx
      have he := hx.1
      linarith
  · refine ⟨((i,j-1),true),?_⟩
    rintro x ⟨t,ht,rfl⟩
    change edgePoint q i j .diagonal t ∈ frontier (triangle q i (j-1) true)
    obtain ⟨h1,h2⟩ := hpoint t
    simp [edgeVector] at h1 h2
    rw [frontier]
    constructor
    · apply subset_closure
      rw [triangle_positive_iff q hq]
      push_cast
      exact ⟨by linarith [ht.1],by linarith [ht.2],by nlinarith⟩
    · intro hx
      rw [triangle_interior_positive q hq] at hx
      have he := hx.2.2
      push_cast at he
      nlinarith

lemma matched_copies_zero_edges (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (C : TriangleIndex → Prop) (u : Point → ℝ)
    (hmatch : ∀ n, Set.EqOn u (selectedCopies q m C n) (indexedTriangle q n)) :
    ∀ i j d x, x ∈ (GridFace.edge i j d).carrier q → u x=0 := by
  classical
  intro i j d x hx
  obtain ⟨n,hn⟩ := edge_on_triangle_frontier q hq i j d
  have hfront := hn hx
  have hcell : x ∈ indexedTriangle q n := by
    have he := frontier_subset_closure hfront
    have hc : IsClosed (indexedTriangle q n) := triangle_closed q hq n.1.1 n.1.2 n.2
    rw [hc.closure_eq] at he
    exact he
  rw [hmatch n hcell]
  by_cases hC : C n
  · simpa only [selectedCopies,if_pos hC] using triangleCopy_boundary q m hq hm n x hfront
  · simp [selectedCopies,hC]

end Equivariant
