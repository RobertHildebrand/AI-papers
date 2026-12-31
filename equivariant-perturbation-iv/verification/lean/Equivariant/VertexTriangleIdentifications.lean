import Equivariant.VertexRelations
import Equivariant.CanonicalTransportEquivalence
import Equivariant.FaceEquations

namespace Equivariant

/-- The signed identification and its value equation are extracted from
an actual vertex-first face relation. -/
theorem vertex_triangle_first_identification (q : ℕ) (a b i j k l : ℤ) (o p : Bool)
    (hv : (FaceTriple.mk (.vertex a b) (.triangle i j o) (.triangle k l p)).Valid q)
    (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ (GridFace.vertex a b).carrier q, ∀ y ∈ triangle q i j o,
      x+y ∈ triangle q k l p → u x+u y=u (x+y)) :
    ∃ g : SignedMove, OnGrid q g.shift ∧ g.apply '' triangle q i j o=triangle q k l p ∧
      ∀ x ∈ triangle q i j o, u (g.apply x)=g.sign*u x := by
  let v : Point := ((a:ℝ)/q,(b:ℝ)/q)
  have hmap := vertex_first_image v (triangle q i j o) (triangle q k l p) hv.2.1 hv.2.2
  have hzero : u v=0 := hz v ⟨a,b,rfl⟩
  have he := (vertex_first_equation_iff v _ _ hmap u hzero).mp hadd
  let g : SignedMove := ⟨1,v,Or.inl rfl⟩
  have hg : g.apply=(fun x => v+x) := by funext x; simp [g,SignedMove.apply,add_comm]
  refine ⟨g,⟨a,b,rfl⟩,by rw [hg]; exact hmap,?_⟩
  intro x hx
  rw [hg]
  change u (v+x)=1*u x
  simpa only [one_mul] using he x hx

/-- A vertex in the sum slot induces central reflection and the matching
minus sign on function values. -/
theorem vertex_triangle_sum_identification (q : ℕ) (i j k l a b : ℤ) (o p : Bool)
    (hv : (FaceTriple.mk (.triangle i j o) (.triangle k l p) (.vertex a b)).Valid q)
    (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0)
    (hadd : ∀ x ∈ triangle q i j o, ∀ y ∈ triangle q k l p,
      x+y ∈ (GridFace.vertex a b).carrier q → u x+u y=u (x+y)) :
    ∃ g : SignedMove, OnGrid q g.shift ∧ g.apply '' triangle q i j o=triangle q k l p ∧
      ∀ x ∈ triangle q i j o, u (g.apply x)=g.sign*u x := by
  let v : Point := ((a:ℝ)/q,(b:ℝ)/q)
  have hmap := vertex_sum_image v (triangle q i j o) (triangle q k l p) hv.1 hv.2.1
  have hzero : u v=0 := hz v ⟨a,b,rfl⟩
  have hadd' : ∀ x ∈ triangle q i j o, ∀ y ∈ triangle q k l p, x+y=v → u x+u y=u v := by
    intro x hx y hy he
    have h := hadd x hx y hy (by exact he)
    rwa [he] at h
  have he := (vertex_sum_equation_iff v _ _ hmap u hzero).mp hadd'
  let g : SignedMove := ⟨-1,v,Or.inr rfl⟩
  have hg : g.apply=(fun x => v-x) := by funext x; simp [g,SignedMove.apply,sub_eq_add_neg,add_comm]
  refine ⟨g,⟨a,b,rfl⟩,by rw [hg]; exact hmap,?_⟩
  intro x hx
  rw [hg]
  change u (v-x)=(-1)*u x
  simpa only [neg_one_mul] using he x hx

end Equivariant
