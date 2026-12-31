import Equivariant.EdgeTriangleProfiles
import Equivariant.TwoEdgePermutations
import Equivariant.ThreeTriangleRelations

namespace Equivariant

def ZeroCoarseEdges (q : ℕ) (u : Point → ℝ) : Prop :=
  ∀ i j d x, x ∈ (GridFace.edge i j d).carrier q → u x=0

lemma zeroCoarseEdges_negative (q : ℕ) (u : Point → ℝ) (hu : ZeroCoarseEdges q u) :
    ZeroCoarseEdges q (fun x => -u (-x)) := by
  intro i j d x hx
  have h := (GridFace.edge i j d).negate_mem q x hx
  rw [GridFace.negate_edge] at h
  change -u (-x)=0
  rw [hu _ _ _ (-x) h,neg_zero]

theorem edge_triangle_profiles_zero (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d : EdgeDirection) (b₂ b₃ : Bool)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.triangle i₂ j₂ b₂) (.triangle i₃ j₃ b₃)).Valid q)
    (a b c : Point → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hz : ∀ x, OnGrid q x → a x=0) (hbedge : ZeroCoarseEdges q b) (hcedge : ZeroCoarseEdges q c)
    (hadd : ∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q,
      ∀ y ∈ triangle q i₂ j₂ b₂, x+y ∈ triangle q i₃ j₃ b₃ → a x+b y=c (x+y)) :
    (∀ x ∈ triangle q i₂ j₂ b₂, b x=0) ∧ (∀ x ∈ triangle q i₃ j₃ b₃, c x=0) := by
  obtain ⟨_,hJ,hK⟩ := edge_triangle_triangle_profile_fibers interval q hq _ _ _ _ _ _ d b₂ b₃
    hv a b c ha hb hc hz hadd
  exact ⟨parallel_triangle_zero_of_zero_edges q i₂ j₂ b₂ d b
      (fun x hx y hy he => hJ x hx y hy ((normal_eq_iff_parallel d x y).mp he)) hbedge,
    parallel_triangle_zero_of_zero_edges q i₃ j₃ b₃ d c
      (fun x hx y hy he => hK x hx y hy ((normal_eq_iff_parallel d x y).mp he)) hcedge⟩

/-- The zero-edge conclusion also holds when the edge is the sum face.
Signed profile transfer, rather than an oddness assumption, handles it. -/
theorem triangle_triangle_edge_zero (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (b₁ b₂ : Bool) (d : EdgeDirection)
    (hv : (FaceTriple.mk (.triangle i₁ j₁ b₁) (.triangle i₂ j₂ b₂) (.edge i₃ j₃ d)).Valid q)
    (u : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0)
    (hedge : ZeroCoarseEdges q u)
    (hadd : ∀ x ∈ triangle q i₁ j₁ b₁, ∀ y ∈ triangle q i₂ j₂ b₂,
      x+y ∈ (GridFace.edge i₃ j₃ d).carrier q → u x+u y=u (x+y)) :
    (∀ x ∈ triangle q i₁ j₁ b₁, u x=0) ∧ (∀ x ∈ triangle q i₂ j₂ b₂, u x=0) := by
  let v := fun x : Point => -u (-x)
  have hvcont : Continuous v := (hu.comp continuous_neg).neg
  have hvzero : ∀ x, OnGrid q x → v x=0 := by intro x hx; simp [v,hz (-x) hx.neg]
  have hv' := hv.rotate q _
  change (FaceTriple.mk (.triangle i₂ j₂ b₂) (GridFace.edge i₃ j₃ d).negate
    (.triangle (-i₁) (-j₁) (!b₁))).Valid q at hv'
  rw [GridFace.negate_edge] at hv'
  have hv'' := FaceTriple.Valid.swap q _ _ _ hv'
  have he := (face_equation_rotate_iff q (.triangle i₁ j₁ b₁) (.triangle i₂ j₂ b₂)
    (.edge i₃ j₃ d) u u u).mp hadd
  rw [GridFace.negate_edge] at he
  change ∀ y ∈ triangle q i₂ j₂ b₂,
    ∀ x ∈ (GridFace.edge (edgeNegBase i₃ j₃ d).1 (edgeNegBase i₃ j₃ d).2 d).carrier q,
      y+x ∈ triangle q (-i₁) (-j₁) (!b₁) → u y+v x=v (y+x) at he
  have hadd' : ∀ x ∈ (GridFace.edge (edgeNegBase i₃ j₃ d).1 (edgeNegBase i₃ j₃ d).2 d).carrier q,
      ∀ y ∈ triangle q i₂ j₂ b₂, x+y ∈ triangle q (-i₁) (-j₁) (!b₁) → v x+u y=v (x+y) := by
    intro x hx y hy hxy
    simpa only [add_comm,GridFace.carrier] using he y hy x hx (by simpa only [add_comm,GridFace.carrier] using hxy)
  obtain ⟨hJ,hI⟩ := edge_triangle_profiles_zero interval q hq _ _ _ _ _ _ d b₂ (!b₁)
    hv'' v u v hvcont hu hvcont hvzero hedge (zeroCoarseEdges_negative q u hedge) hadd'
  refine ⟨?_,hJ⟩
  intro x hx
  have h := hI (-x) ((GridFace.triangle i₁ j₁ b₁).negate_mem q x hx)
  simpa only [v,neg_neg,neg_eq_zero] using h

/-- Every relation without a vertex is zero on all three faces when the
coarse edge traces vanish. This exhausts all face orders directly. -/
theorem nonvertex_relation_zero (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (I J K : GridFace)
    (hI : I.kind ≠ .vertex) (hJ : J.kind ≠ .vertex) (hK : K.kind ≠ .vertex)
    (hv : (FaceTriple.mk I J K).Valid q)
    (u : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0)
    (hedge : ZeroCoarseEdges q u)
    (hadd : ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → u x+u y=u (x+y)) :
    (∀ x ∈ I.carrier q, u x=0) ∧ (∀ x ∈ J.carrier q, u x=0) ∧ (∀ x ∈ K.carrier q, u x=0) := by
  have third (I J K : GridFace) (hv : (FaceTriple.mk I J K).Valid q)
      (he : ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → u x+u y=u (x+y))
      (hI : ∀ x ∈ I.carrier q, u x=0) (hJ : ∀ x ∈ J.carrier q, u x=0) :
      ∀ z ∈ K.carrier q, u z=0 := by
    intro z hz
    obtain ⟨x,hx,y,hy,hxy⟩ := hv.2.2 z hz
    have h := he x hx y hy (hxy ▸ hz)
    rw [hI x hx,hJ y hy,hxy] at h
    linarith
  have first (I J K : GridFace) (hv : (FaceTriple.mk I J K).Valid q)
      (he : ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → u x+u y=u (x+y))
      (hJ : ∀ x ∈ J.carrier q, u x=0) (hK : ∀ x ∈ K.carrier q, u x=0) :
      ∀ x ∈ I.carrier q, u x=0 := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hv.1 x hx
    have h := he x hx y hy hxy
    rw [hJ y hy,hK (x+y) hxy] at h
    linarith
  cases I with
  | vertex i j => exact False.elim (hI rfl)
  | edge i j d =>
    cases J with
    | vertex k l => exact False.elim (hJ rfl)
    | edge k l e =>
      exact ⟨hedge i j d,hedge k l e,third _ _ K hv hadd (hedge i j d) (hedge k l e)⟩
    | triangle k l b =>
      cases K with
      | vertex a c => exact False.elim (hK rfl)
      | edge a c e =>
        have hs := FaceTriple.Valid.swap q _ _ _ hv
        have he : ∀ x ∈ triangle q k l b, ∀ y ∈ (GridFace.edge i j d).carrier q,
            x+y ∈ (GridFace.edge a c e).carrier q → u x+u y=u (x+y) := by
          intro x hx y hy hxy
          simpa only [add_comm,GridFace.carrier] using hadd y hy x hx (by simpa only [add_comm,GridFace.carrier] using hxy)
        exact ⟨hedge i j d,first _ _ _ hs he (hedge i j d) (hedge a c e),hedge a c e⟩
      | triangle a c e =>
        obtain ⟨h₂,h₃⟩ := edge_triangle_zero_of_zero_edges interval q hq i j k l a c d b e hv u hu hz hedge hadd
        exact ⟨hedge i j d,h₂,h₃⟩
  | triangle i j b =>
    cases J with
    | vertex k l => exact False.elim (hJ rfl)
    | edge k l d =>
      cases K with
      | vertex a c => exact False.elim (hK rfl)
      | edge a c e => exact ⟨first _ _ _ hv hadd (hedge k l d) (hedge a c e),hedge k l d,hedge a c e⟩
      | triangle a c e =>
        have hs := FaceTriple.Valid.swap q _ _ _ hv
        have he : ∀ x ∈ (GridFace.edge k l d).carrier q, ∀ y ∈ triangle q i j b,
            x+y ∈ triangle q a c e → u x+u y=u (x+y) := by
          intro x hx y hy hxy
          simpa only [add_comm,GridFace.carrier] using hadd y hy x hx (by simpa only [add_comm,GridFace.carrier] using hxy)
        obtain ⟨h₁,h₃⟩ := edge_triangle_zero_of_zero_edges interval q hq k l i j a c d b e hs u hu hz hedge he
        exact ⟨h₁,hedge k l d,h₃⟩
    | triangle k l c =>
      cases K with
      | vertex a z => exact False.elim (hK rfl)
      | edge a z d =>
        obtain ⟨h₁,h₂⟩ := triangle_triangle_edge_zero interval q hq i j k l a z b c d hv u hu hz hedge hadd
        exact ⟨h₁,h₂,hedge a z d⟩
      | triangle a z d => exact three_triangle_relation_zero interval q hq i j k l a z b c d hv u hu hz hadd

end Equivariant
