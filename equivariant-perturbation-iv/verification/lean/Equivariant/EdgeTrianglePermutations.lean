import Equivariant.EdgeTriangleProfileReduction
import Equivariant.TwoEdgePermutations

namespace Equivariant

lemma face_equation_swap_iff (q : ℕ) (I J K : GridFace) (a b c : Point → ℝ) :
    (∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → a x+b y=c (x+y)) ↔
    (∀ y ∈ J.carrier q, ∀ x ∈ I.carrier q, y+x ∈ K.carrier q → b y+a x=c (y+x)) := by
  constructor <;> intro h x hx y hy hxy
  · simpa only [add_comm] using h y hy x hx (by simpa only [add_comm] using hxy)
  · simpa only [add_comm] using h y hy x hx (by simpa only [add_comm] using hxy)

lemma parallel_fibers_negate (q : ℕ) (I : GridFace) (d : EdgeDirection) (u : Point → ℝ) :
    ParallelFibers d (I.negate.carrier q) (fun x => -u (-x)) ↔ ParallelFibers d (I.carrier q) u := by
  constructor
  · intro h x hx y hy hxy
    have he := h (-x) (I.negate_mem q x hx) (-y) (I.negate_mem q y hy)
      (by simp only [map_neg,hxy])
    simpa only [neg_neg,neg_inj] using he
  · intro h x hx y hy hxy
    have he := h (-x) ((I.negate_mem_iff q x).mp hx) (-y) ((I.negate_mem_iff q y).mp hy)
      (by simp only [map_neg,hxy])
    exact congrArg Neg.neg he

lemma face_zero_negate_iff (q : ℕ) (I : GridFace) (u : Point → ℝ) :
    (∀ x ∈ I.negate.carrier q, -u (-x)=0) ↔ (∀ x ∈ I.carrier q, u x=0) := by
  constructor
  · intro h x hx
    simpa only [neg_neg,neg_eq_zero] using h (-x) (I.negate_mem q x hx)
  · intro h x hx
    rw [h (-x) ((I.negate_mem_iff q x).mp hx),neg_zero]

/-- The same full local equivalence when the edge occurs as the sum face.
The signed transverse trace is displayed explicitly; no global oddness
of the solution is assumed. -/
theorem triangle_triangle_edge_relation_iff (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (b₁ b₂ : Bool) (d : EdgeDirection)
    (hv : (FaceTriple.mk (.triangle i₁ j₁ b₁) (.triangle i₂ j₂ b₂) (.edge i₃ j₃ d)).Valid q)
    (u : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0) :
    ∃ reverse : Bool,
      (∀ x ∈ triangle q i₁ j₁ b₁, ∀ y ∈ triangle q i₂ j₂ b₂,
        x+y ∈ (GridFace.edge i₃ j₃ d).carrier q → u x+u y=u (x+y)) ↔
      ((∀ x ∈ (GridFace.edge i₃ j₃ d).carrier q, u x=0) ∧
       ParallelFibers d (triangle q i₁ j₁ b₁) u ∧ ParallelFibers d (triangle q i₂ j₂ b₂) u ∧
       ∀ t ∈ Set.Icc (0:ℝ) 1, u (triangleTransverse q i₂ j₂ b₂ d t)=
         -u (-(triangleTransverse q (-i₁) (-j₁) (!b₁) d (edgeParameter reverse t)))) := by
  let v := fun x : Point => -u (-x)
  have hvcont : Continuous v := (hu.comp continuous_neg).neg
  have hvzero : ∀ x, OnGrid q x → v x=0 := by intro x hx; simp [v,hz (-x) hx.neg]
  have hv' := hv.rotate q _
  change (FaceTriple.mk (.triangle i₂ j₂ b₂) (GridFace.edge i₃ j₃ d).negate
    (.triangle (-i₁) (-j₁) (!b₁))).Valid q at hv'
  rw [GridFace.negate_edge] at hv'
  have hv'' := FaceTriple.Valid.swap q _ _ _ hv'
  obtain ⟨r,hr⟩ := edge_triangle_profiles_iff interval q hq
    (edgeNegBase i₃ j₃ d).1 (edgeNegBase i₃ j₃ d).2 i₂ j₂ (-i₁) (-j₁) d b₂ (!b₁)
    hv'' v u v hvcont hu hvcont hvzero
  have hrot := face_equation_rotate_iff q (.triangle i₁ j₁ b₁) (.triangle i₂ j₂ b₂)
    (.edge i₃ j₃ d) u u u
  have hswap := face_equation_swap_iff q (.triangle i₂ j₂ b₂) (GridFace.edge i₃ j₃ d).negate
    (GridFace.triangle i₁ j₁ b₁).negate u v v
  rw [GridFace.negate_edge] at hrot hswap
  have hall := (hrot.trans hswap).trans hr
  have hzero := face_zero_negate_iff q (.edge i₃ j₃ d) u
  rw [GridFace.negate_edge] at hzero
  have hfiber := parallel_fibers_negate q (.triangle i₁ j₁ b₁) d u
  refine ⟨r,?_⟩
  constructor
  · intro h
    obtain ⟨hz',hJ,hI,ht⟩ := hall.mp h
    exact ⟨hzero.mp hz',hfiber.mp hI,hJ,ht⟩
  · rintro ⟨hz',hI,hJ,ht⟩
    exact hall.mpr ⟨hzero.mpr hz',hJ,hfiber.mpr hI,ht⟩

/-- The remaining input order is a plain swap of the two summands. -/
theorem triangle_edge_triangle_relation_iff (interval : ConvexDomainIntervalLemma)
    (q : ℕ) (hq : 0 < q) (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (b₁ b₃ : Bool) (d : EdgeDirection)
    (hv : (FaceTriple.mk (.triangle i₁ j₁ b₁) (.edge i₂ j₂ d) (.triangle i₃ j₃ b₃)).Valid q)
    (u : Point → ℝ) (hu : Continuous u) (hz : ∀ x, OnGrid q x → u x=0) :
    ∃ reverse : Bool,
      (∀ x ∈ triangle q i₁ j₁ b₁, ∀ y ∈ (GridFace.edge i₂ j₂ d).carrier q,
        x+y ∈ triangle q i₃ j₃ b₃ → u x+u y=u (x+y)) ↔
      ((∀ x ∈ (GridFace.edge i₂ j₂ d).carrier q, u x=0) ∧
       ParallelFibers d (triangle q i₁ j₁ b₁) u ∧ ParallelFibers d (triangle q i₃ j₃ b₃) u ∧
       ∀ t ∈ Set.Icc (0:ℝ) 1, u (triangleTransverse q i₁ j₁ b₁ d t)=
         u (triangleTransverse q i₃ j₃ b₃ d (edgeParameter reverse t))) := by
  obtain ⟨r,hr⟩ := edge_triangle_relation_iff interval q hq i₂ j₂ i₁ j₁ i₃ j₃ d b₁ b₃
    (FaceTriple.Valid.swap q _ _ _ hv) u hu hz
  exact ⟨r,(face_equation_swap_iff q (.triangle i₁ j₁ b₁) (.edge i₂ j₂ d)
    (.triangle i₃ j₃ b₃) u u u).trans hr⟩

end Equivariant
