import Equivariant.GridSkeleton
import Equivariant.VertexRelations
import Equivariant.FaceKinds

namespace Equivariant

def SelectedFace (C : TriangleIndex → Prop) : GridFace → Prop
  | .triangle i j b => C ((i,j),b)
  | _ => False

lemma selectedFace_iff (C : TriangleIndex → Prop) (I : GridFace) :
    SelectedFace C I ↔ ∃ n : TriangleIndex, I=.triangle n.1.1 n.1.2 n.2 ∧ C n := by
  cases I with
  | vertex i j => simp [SelectedFace]
  | edge i j d => simp [SelectedFace]
  | triangle i j b =>
    constructor
    · intro h
      exact ⟨((i,j),b),rfl,h⟩
    · rintro ⟨⟨⟨k,l⟩,c⟩,he,h⟩
      cases he
      exact h

/-- A free family may meet a relation only in a vertex-mediated triangle
identification. Otherwise all participating faces must be inactive. -/
def FreeFaceRelation (C : TriangleIndex → Prop) (r : FaceTriple) : Prop :=
  (r.first.kind=.vertex ∧ (SelectedFace C r.second ↔ SelectedFace C r.third)) ∨
  (r.second.kind=.vertex ∧ (SelectedFace C r.first ↔ SelectedFace C r.third)) ∨
  (r.third.kind=.vertex ∧ (SelectedFace C r.first ↔ SelectedFace C r.second)) ∨
  (¬SelectedFace C r.first ∧ ¬SelectedFace C r.second ∧ ¬SelectedFace C r.third)

lemma matched_copies_zero_inactive (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (C : TriangleIndex → Prop) (u : Point → ℝ)
    (hz : ∀ x, OnGrid q x → u x=0)
    (hmatch : ∀ n, Set.EqOn u (selectedCopies q m C n) (indexedTriangle q n)) :
    ∀ I : GridFace, ¬SelectedFace C I → ∀ x ∈ I.carrier q, u x=0 := by
  classical
  intro I hI x hx
  cases I with
  | vertex i j =>
    simp only [GridFace.carrier,Set.mem_singleton_iff] at hx
    subst x
    exact hz _ ⟨i,j,rfl⟩
  | edge i j d => exact matched_copies_zero_edges q m hq hm C u hmatch i j d x hx
  | triangle i j b =>
    change ¬C ((i,j),b) at hI
    have h := hmatch ((i,j),b) hx
    simpa only [selectedCopies,if_neg hI,Pi.zero_apply] using h

/-- The original vertex-first equation follows from the selected-family
transport equations; inactive faces simply carry zero. -/
lemma free_vertex_first (q : ℕ) (C : TriangleIndex → Prop) (u : Point → ℝ)
    (hz : ∀ x, OnGrid q x → u x=0)
    (hinactive : ∀ I : GridFace, ¬SelectedFace C I → ∀ x ∈ I.carrier q, u x=0)
    (hident : ∀ i j (g : SignedMove),
      Set.MapsTo g.apply (indexedTriangle q i) (indexedTriangle q j) →
      (C i ↔ C j) → ∀ x ∈ indexedTriangle q i, u (g.apply x)=g.sign*u x)
    (i j : ℤ) (J K : GridFace) (hv : (FaceTriple.mk (.vertex i j) J K).Valid q)
    (hC : SelectedFace C J ↔ SelectedFace C K) :
    ∀ x ∈ (GridFace.vertex i j).carrier q, ∀ y ∈ J.carrier q,
      x+y ∈ K.carrier q → u x+u y=u (x+y) := by
  let p : Point := ((i:ℝ)/q,(j:ℝ)/q)
  have hp : u p=0 := hz p ⟨i,j,rfl⟩
  by_cases hJ : SelectedFace C J
  · obtain ⟨n,rfl,hn⟩ := (selectedFace_iff C J).mp hJ
    obtain ⟨k,rfl,hk⟩ := (selectedFace_iff C K).mp (hC.mp hJ)
    have heq := vertex_first_image p (indexedTriangle q n) (indexedTriangle q k) hv.2.1 hv.2.2
    let g : SignedMove := ⟨1,p,Or.inl rfl⟩
    have hmap : Set.MapsTo g.apply (indexedTriangle q n) (indexedTriangle q k) := by
      intro y hy
      have hmem : p+y ∈ indexedTriangle q k := by rw [←heq]; exact ⟨y,hy,rfl⟩
      change (1:ℝ) • y+p ∈ _
      simpa [add_comm] using hmem
    intro x hx y hy hxy
    have hx' : x=p := Set.mem_singleton_iff.mp hx
    rw [hx',hp,zero_add]
    have h := hident n k g hmap hC y hy
    change u ((1:ℝ) • y+p)=1*u y at h
    simpa [add_comm] using h.symm
  · have hK : ¬SelectedFace C K := fun h => hJ (hC.mpr h)
    intro x hx y hy hxy
    have hx' : x=p := Set.mem_singleton_iff.mp hx
    rw [hx',hp,hinactive J hJ y hy,hinactive K hK (p+y) (hx' ▸ hxy),add_zero]

lemma free_vertex_sum (q : ℕ) (C : TriangleIndex → Prop) (u : Point → ℝ)
    (hz : ∀ x, OnGrid q x → u x=0)
    (hinactive : ∀ I : GridFace, ¬SelectedFace C I → ∀ x ∈ I.carrier q, u x=0)
    (hident : ∀ i j (g : SignedMove),
      Set.MapsTo g.apply (indexedTriangle q i) (indexedTriangle q j) →
      (C i ↔ C j) → ∀ x ∈ indexedTriangle q i, u (g.apply x)=g.sign*u x)
    (i j : ℤ) (I J : GridFace) (hv : (FaceTriple.mk I J (.vertex i j)).Valid q)
    (hC : SelectedFace C I ↔ SelectedFace C J) :
    ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q,
      x+y ∈ (GridFace.vertex i j).carrier q → u x+u y=u (x+y) := by
  let p : Point := ((i:ℝ)/q,(j:ℝ)/q)
  have hp : u p=0 := hz p ⟨i,j,rfl⟩
  by_cases hI : SelectedFace C I
  · obtain ⟨n,rfl,hn⟩ := (selectedFace_iff C I).mp hI
    obtain ⟨k,rfl,hk⟩ := (selectedFace_iff C J).mp (hC.mp hI)
    have heq := vertex_sum_image p (indexedTriangle q n) (indexedTriangle q k) hv.1 hv.2.1
    let g : SignedMove := ⟨-1,p,Or.inr rfl⟩
    have hmap : Set.MapsTo g.apply (indexedTriangle q n) (indexedTriangle q k) := by
      intro x hx
      have hmem : p-x ∈ indexedTriangle q k := by rw [←heq]; exact ⟨x,hx,rfl⟩
      change (-1:ℝ) • x+p ∈ _
      simpa [sub_eq_add_neg,add_comm] using hmem
    intro x hx y hy hxy
    have he : x+y=p := Set.mem_singleton_iff.mp hxy
    have hy' : y=p-x := by rw [←he]; module
    have h := hident n k g hmap hC x hx
    change u ((-1:ℝ) • x+p)= -1*u x at h
    have hneg : u (p-x)= -u x := by simpa [sub_eq_add_neg,add_comm] using h
    rw [he,hp,hy',hneg]
    ring
  · have hJ : ¬SelectedFace C J := fun h => hI (hC.mpr h)
    intro x hx y hy hxy
    have he : x+y=p := Set.mem_singleton_iff.mp hxy
    rw [hinactive I hI x hx,hinactive J hJ y hy,he,hp,add_zero]

lemma free_face_relation_satisfied (q : ℕ) (C : TriangleIndex → Prop) (u : Point → ℝ)
    (hz : ∀ x, OnGrid q x → u x=0)
    (hinactive : ∀ I : GridFace, ¬SelectedFace C I → ∀ x ∈ I.carrier q, u x=0)
    (hident : ∀ i j (g : SignedMove),
      Set.MapsTo g.apply (indexedTriangle q i) (indexedTriangle q j) →
      (C i ↔ C j) → ∀ x ∈ indexedTriangle q i, u (g.apply x)=g.sign*u x)
    (r : FaceTriple) (hv : r.Valid q) (hfree : FreeFaceRelation C r) :
    ∀ x ∈ r.first.carrier q, ∀ y ∈ r.second.carrier q,
      x+y ∈ r.third.carrier q → u x+u y=u (x+y) := by
  rcases r with ⟨I,J,K⟩
  rcases hfree with ⟨hI,hC⟩ | ⟨hJ,hC⟩ | ⟨hK,hC⟩ | ⟨hI,hJ,hK⟩
  · obtain ⟨i,j,rfl⟩ := (kind_vertex_iff I).mp hI
    exact free_vertex_first q C u hz hinactive hident i j J K hv hC
  · obtain ⟨i,j,rfl⟩ := (kind_vertex_iff J).mp hJ
    have h := free_vertex_first q C u hz hinactive hident i j I K
      (FaceTriple.Valid.swap q I _ K hv) hC
    intro x hx y hy hxy
    have he := h y hy x hx (by simpa only [add_comm] using hxy)
    simpa only [add_comm] using he
  · obtain ⟨i,j,rfl⟩ := (kind_vertex_iff K).mp hK
    exact free_vertex_sum q C u hz hinactive hident i j I J hv hC
  · intro x hx y hy hxy
    rw [hinactive I hI x hx,hinactive J hJ y hy,hinactive K hK (x+y) hxy,add_zero]

/-- The free-component branch of the finite-witness theorem, with every
original face equation checked. The remaining structural task is to identify
such a free family or reduce all interiors to edge data. -/
theorem free_family_finite_witness (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (S : FaceSystem q) (C : TriangleIndex → Prop) (hC : ∃ i, C i)
    (hperiod : ∀ (k l : ℤ) i, C (shiftTriangleIndex q k l i) ↔ C i)
    (hfree : ∀ k, FreeFaceRelation C (S.relation k)) :
    ∃ u : Point → ℝ, S.Solution u ∧ PiecewiseAffine (m*q) u ∧
      ∃ z, OnGrid (m*q) z ∧ u z ≠ 0 := by
  obtain ⟨u,hu,hup,huz,hnonzero,hmatch,hident⟩ := periodic_component_tent q m hq hm C hC hperiod
  have hinactive := matched_copies_zero_inactive q m hq hm C u huz hmatch
  refine ⟨u,⟨hu.1,hup,huz,?_⟩,hu,hnonzero⟩
  intro k
  exact free_face_relation_satisfied q C u huz hinactive hident (S.relation k) (S.valid k) (hfree k)

end Equivariant
