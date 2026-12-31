import Equivariant.FreeFaceRelations

namespace Equivariant

def triangleFace (i : TriangleIndex) : GridFace := .triangle i.1.1 i.1.2 i.2

/-- Triangle identifications induced by original vertex relations, together
with the integer translations required by periodicity. -/
def TriangleAdjacency {q : ℕ} (S : FaceSystem q) (i j : TriangleIndex) : Prop :=
  (∃ k l : ℤ, j=shiftTriangleIndex q k l i) ∨
  ∃ k, ((S.relation k).first.kind=.vertex ∧
          (S.relation k).second=triangleFace i ∧ (S.relation k).third=triangleFace j) ∨
        ((S.relation k).second.kind=.vertex ∧
          (S.relation k).first=triangleFace i ∧ (S.relation k).third=triangleFace j) ∨
        ((S.relation k).third.kind=.vertex ∧
          (S.relation k).first=triangleFace i ∧ (S.relation k).second=triangleFace j)

/-- A triangle participating in a relation with no vertex has an interior
constraint. The unmarked components are the free ones in the reduction. -/
def ConstrainedTriangle {q : ℕ} (S : FaceSystem q) (i : TriangleIndex) : Prop :=
  ∃ k, (S.relation k).first.kind ≠ .vertex ∧ (S.relation k).second.kind ≠ .vertex ∧
    (S.relation k).third.kind ≠ .vertex ∧
    ((S.relation k).first=triangleFace i ∨ (S.relation k).second=triangleFace i ∨
      (S.relation k).third=triangleFace i)

lemma component_step_iff {ι : Type*} (r : ι → ι → Prop) (root i j : ι) (h : r i j) :
    Relation.EqvGen r root i ↔ Relation.EqvGen r root j := by
  exact ⟨fun hi => .trans _ _ _ hi (.rel _ _ h),
    fun hj => .trans _ _ _ hj (.symm _ _ (.rel _ _ h))⟩

lemma selected_same_kind (C : TriangleIndex → Prop) (I J : GridFace)
    (hkind : I.kind=J.kind)
    (htri : ∀ i j, I=triangleFace i → J=triangleFace j → (C i ↔ C j)) :
    SelectedFace C I ↔ SelectedFace C J := by
  cases I with
  | vertex i j => cases J <;> simp_all [GridFace.kind,SelectedFace]
  | edge i j d => cases d <;> cases J <;> simp_all [GridFace.kind,SelectedFace]
  | triangle i j b =>
    cases J with
    | vertex k l => simp [GridFace.kind] at hkind
    | edge k l d => cases d <;> simp [GridFace.kind] at hkind
    | triangle k l c => exact htri ((i,j),b) ((k,l),c) rfl rfl

/-- A graph component avoiding the marked triangles automatically gives
all the free-family conditions required by the original face equations. -/
theorem unmarked_component_free (q : ℕ) (hq : 0 < q) (S : FaceSystem q) (root : TriangleIndex)
    (hfree : ∀ i, Relation.EqvGen (TriangleAdjacency S) root i → ¬ConstrainedTriangle S i) :
    (∀ k l i, Relation.EqvGen (TriangleAdjacency S) root (shiftTriangleIndex q k l i) ↔
      Relation.EqvGen (TriangleAdjacency S) root i) ∧
    ∀ k, FreeFaceRelation (Relation.EqvGen (TriangleAdjacency S) root) (S.relation k) := by
  let C := Relation.EqvGen (TriangleAdjacency S) root
  have hstep : ∀ i j, TriangleAdjacency S i j → (C i ↔ C j) :=
    fun i j h => component_step_iff _ root i j h
  refine ⟨fun k l i => (hstep i _ (Or.inl ⟨k,l,rfl⟩)).symm,?_⟩
  intro k
  let r := S.relation k
  have hv : r.Valid q := S.valid k
  by_cases h1 : r.first.kind=.vertex
  · left
    refine ⟨h1,?_⟩
    obtain ⟨a,b,hvertex⟩ := (kind_vertex_iff r.first).mp h1
    have hkind : r.second.kind=r.third.kind := by
      have hv' : (FaceTriple.mk (.vertex a b) r.second r.third).Valid q := by
        simpa only [←hvertex] using hv
      exact valid_vertex_first_kind q hq a b r.second r.third hv'
    apply selected_same_kind C r.second r.third hkind
    intro i j hi hj
    exact hstep i j (Or.inr ⟨k,Or.inl ⟨h1,hi,hj⟩⟩)
  by_cases h2 : r.second.kind=.vertex
  · right; left
    refine ⟨h2,?_⟩
    obtain ⟨a,b,hvertex⟩ := (kind_vertex_iff r.second).mp h2
    have hkind : r.first.kind=r.third.kind := by
      have hv' := FaceTriple.Valid.swap q r.first r.second r.third hv
      rw [hvertex] at hv'
      exact valid_vertex_first_kind q hq a b r.first r.third hv'
    apply selected_same_kind C r.first r.third hkind
    intro i j hi hj
    exact hstep i j (Or.inr ⟨k,Or.inr (Or.inl ⟨h2,hi,hj⟩)⟩)
  by_cases h3 : r.third.kind=.vertex
  · right; right; left
    refine ⟨h3,?_⟩
    obtain ⟨a,b,hvertex⟩ := (kind_vertex_iff r.third).mp h3
    have hkind : r.first.kind=r.second.kind := by
      have hv' : (FaceTriple.mk r.first r.second (.vertex a b)).Valid q := by
        simpa only [←hvertex] using hv
      exact valid_vertex_sum_kind q hq a b r.first r.second hv'
    apply selected_same_kind C r.first r.second hkind
    intro i j hi hj
    exact hstep i j (Or.inr ⟨k,Or.inr (Or.inr ⟨h3,hi,hj⟩)⟩)
  · right; right; right
    have inactive (I : GridFace) (hI : I=r.first ∨ I=r.second ∨ I=r.third) : ¬SelectedFace C I := by
      intro hsel
      obtain ⟨i,hi,hCi⟩ := (selectedFace_iff C I).mp hsel
      apply hfree i hCi
      refine ⟨k,h1,h2,h3,?_⟩
      rcases hI with rfl | rfl | rfl
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    exact ⟨inactive _ (Or.inl rfl),inactive _ (Or.inr (Or.inl rfl)),
      inactive _ (Or.inr (Or.inr rfl))⟩

/-- An unmarked component produces a genuine solution of W_Sigma detected
on G_(mq), for every m >= 3. No interval-lemma hypothesis is used. -/
theorem unmarked_component_witness (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (S : FaceSystem q) (root : TriangleIndex)
    (hfree : ∀ i, Relation.EqvGen (TriangleAdjacency S) root i → ¬ConstrainedTriangle S i) :
    ∃ u : Point → ℝ, S.Solution u ∧ PiecewiseAffine (m*q) u ∧
      ∃ z, OnGrid (m*q) z ∧ u z ≠ 0 := by
  obtain ⟨hperiod,hrelations⟩ := unmarked_component_free q hq S root hfree
  exact free_family_finite_witness q m hq hm S (Relation.EqvGen (TriangleAdjacency S) root)
    ⟨root,.refl _⟩ hperiod hrelations

end Equivariant
