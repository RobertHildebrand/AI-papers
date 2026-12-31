import Equivariant.FilteredSignedFaces
import Equivariant.VertexRelations

namespace Equivariant

theorem filtered_vertex_first (m q : ℕ) (hq : 0 < q) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (a b : ℤ) (J K : GridFace)
    (hv : (FaceTriple.mk (.vertex a b) J K).Valid q)
    (u v : Point → ℝ) (H : FilteredData m q s u v)
    (hzu : ∀ x, OnGrid q x → u x=0) (hzv : ∀ x, OnGrid q x → v x=0)
    (hcanon : ∀ i j b, HasCanonicalVertex (u ∘ trianglePoint q i j b))
    (hadd : ∀ x ∈ (GridFace.vertex a b).carrier q, ∀ y ∈ J.carrier q,
      x+y ∈ K.carrier q → u x+u y=u (x+y)) :
    ∀ x ∈ (GridFace.vertex a b).carrier q, ∀ y ∈ J.carrier q,
      x+y ∈ K.carrier q → v x+v y=v (x+y) := by
  let p : Point := ((a:ℝ)/q,(b:ℝ)/q)
  have hmap := vertex_first_image p (J.carrier q) (K.carrier q) hv.2.1 hv.2.2
  have he := (vertex_first_equation_iff p _ _ hmap u (hzu p ⟨a,b,rfl⟩)).mp hadd
  let g : SignedMove := ⟨1,p,Or.inl rfl⟩
  have hg : g.apply=(fun x => p+x) := by funext x; simp [g,SignedMove.apply,add_comm]
  have hmaps : Set.MapsTo g.apply (J.carrier q) (K.carrier q) := by
    intro x hx
    rw [hg,←hmap]
    exact ⟨x,hx,rfl⟩
  have hvalue : ∀ x ∈ J.carrier q, u (g.apply x)=g.sign*u x := by
    intro x hx
    rw [hg]
    simpa only [g,one_mul] using he x hx
  have hnew := filtered_signed_face_transport m q hq s hs J K
    (valid_vertex_first_kind q hq a b J K hv) g ⟨a,b,rfl⟩ hmaps u v H hzv hcanon hvalue
  apply (vertex_first_equation_iff p _ _ hmap v (hzv p ⟨a,b,rfl⟩)).mpr
  intro x hx
  have h := hnew x hx
  rw [hg] at h
  simpa only [g,one_mul] using h

theorem filtered_vertex_sum (m q : ℕ) (hq : 0 < q) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (I J : GridFace) (a b : ℤ)
    (hv : (FaceTriple.mk I J (.vertex a b)).Valid q)
    (u v : Point → ℝ) (H : FilteredData m q s u v)
    (hzu : ∀ x, OnGrid q x → u x=0) (hzv : ∀ x, OnGrid q x → v x=0)
    (hcanon : ∀ i j b, HasCanonicalVertex (u ∘ trianglePoint q i j b))
    (hadd : ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q,
      x+y ∈ (GridFace.vertex a b).carrier q → u x+u y=u (x+y)) :
    ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q,
      x+y ∈ (GridFace.vertex a b).carrier q → v x+v y=v (x+y) := by
  let p : Point := ((a:ℝ)/q,(b:ℝ)/q)
  have hmap := vertex_sum_image p (I.carrier q) (J.carrier q) hv.1 hv.2.1
  have hadd' : ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y=p → u x+u y=u p := by
    intro x hx y hy he
    have h := hadd x hx y hy he
    rwa [he] at h
  have he := (vertex_sum_equation_iff p _ _ hmap u (hzu p ⟨a,b,rfl⟩)).mp hadd'
  let g : SignedMove := ⟨-1,p,Or.inr rfl⟩
  have hg : g.apply=(fun x => p-x) := by funext x; simp [g,SignedMove.apply,sub_eq_add_neg,add_comm]
  have hmaps : Set.MapsTo g.apply (I.carrier q) (J.carrier q) := by
    intro x hx
    rw [hg,←hmap]
    exact ⟨x,hx,rfl⟩
  have hvalue : ∀ x ∈ I.carrier q, u (g.apply x)=g.sign*u x := by
    intro x hx
    rw [hg]
    simpa only [g,neg_one_mul] using he x hx
  have hnew := filtered_signed_face_transport m q hq s hs I J
    (valid_vertex_sum_kind q hq a b I J hv) g ⟨a,b,rfl⟩ hmaps u v H hzv hcanon hvalue
  have hnew' : ∀ x ∈ I.carrier q, v (p-x)= -v x := by
    intro x hx
    have h := hnew x hx
    rw [hg] at h
    simpa only [g,neg_one_mul] using h
  have hrel := (vertex_sum_equation_iff p _ _ hmap v (hzv p ⟨a,b,rfl⟩)).mpr hnew'
  intro x hx y hy hxy
  have heq : x+y=p := Set.mem_singleton_iff.mp hxy
  rw [heq]
  exact hrel x hx y hy heq

end Equivariant
