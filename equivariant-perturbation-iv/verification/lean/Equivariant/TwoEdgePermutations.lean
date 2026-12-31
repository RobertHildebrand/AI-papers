import Equivariant.TwoEdgeProfiles
import Equivariant.FacePermutation
import Equivariant.GridArithmetic

namespace Equivariant

def edgeNegBase (i j : ℤ) : EdgeDirection → ℤ × ℤ
  | .horizontal => (-i-1,-j)
  | .vertical => (-i,-j-1)
  | .diagonal => (-i-1,-j+1)

lemma GridFace.negate_edge (i j : ℤ) (d : EdgeDirection) :
    (GridFace.edge i j d).negate=.edge (edgeNegBase i j d).1 (edgeNegBase i j d).2 d := by
  cases d <;> rfl

/-- When the triangle is the first input, rotate the signed equation to
the already proved two-input-edge case. The triangle profile carries the
required minus sign; no assumption that u is odd is used. -/
theorem triangle_edge_edge_canonical (q : ℕ) (hq : 0 < q)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d e : EdgeDirection) (h : d ≠ e) (b : Bool)
    (hv : (FaceTriple.mk (.triangle i₁ j₁ b) (.edge i₂ j₂ d) (.edge i₃ j₃ e)).Valid q)
    (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0) :
    ∃ r₁ r₂ : Bool,
      let A := fun s => edgePoint q i₂ j₂ d (edgeParameter r₁ s)
      let B := fun t => edgePoint q (edgeNegBase i₃ j₃ e).1 (edgeNegBase i₃ j₃ e).2 e (edgeParameter r₂ t)
      let U := fun x : Point => -u (-(A x.1+B x.2))
      (∀ x ∈ triangle q i₁ j₁ b, ∀ y ∈ (GridFace.edge i₂ j₂ d).carrier q,
        x+y ∈ (GridFace.edge i₃ j₃ e).carrier q → u x+u y=u (x+y)) ↔
      ((∀ s ∈ Set.Icc (0:ℝ) 1, U (s,0)=u (A s)) ∧
       (∀ t ∈ Set.Icc (0:ℝ) 1, U (0,t)= -u (-(B t))) ∧ CanonicalAtOrigin U) := by
  have hv' := hv.rotate q _
  change (FaceTriple.mk (.edge i₂ j₂ d) (GridFace.edge i₃ j₃ e).negate
    (.triangle (-i₁) (-j₁) (!b))).Valid q at hv'
  rw [GridFace.negate_edge] at hv'
  have hz' : ∀ x, OnGrid q x → -u (-x)=0 := by
    intro x hx
    rw [hz (-x) hx.neg,neg_zero]
  obtain ⟨r₁,r₂,hred⟩ := two_edge_profiles_canonical q hq i₂ j₂
    (edgeNegBase i₃ j₃ e).1 (edgeNegBase i₃ j₃ e).2 (-i₁) (-j₁) d e h (!b)
    hv' u (fun x => -u (-x)) (fun x => -u (-x)) hz hz'
  refine ⟨r₁,r₂,?_⟩
  have hrot := face_equation_rotate_iff q (.triangle i₁ j₁ b) (.edge i₂ j₂ d)
    (.edge i₃ j₃ e) u u u
  rw [GridFace.negate_edge] at hrot
  exact hrot.trans hred

/-- The remaining input order is obtained by swapping x and y before
the signed cyclic reduction. -/
theorem edge_triangle_edge_canonical (q : ℕ) (hq : 0 < q)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d e : EdgeDirection) (h : d ≠ e) (b : Bool)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.triangle i₂ j₂ b) (.edge i₃ j₃ e)).Valid q)
    (u : Point → ℝ) (hz : ∀ x, OnGrid q x → u x=0) :
    ∃ r₁ r₂ : Bool,
      let A := fun s => edgePoint q i₁ j₁ d (edgeParameter r₁ s)
      let B := fun t => edgePoint q (edgeNegBase i₃ j₃ e).1 (edgeNegBase i₃ j₃ e).2 e (edgeParameter r₂ t)
      let U := fun x : Point => -u (-(A x.1+B x.2))
      (∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q, ∀ y ∈ triangle q i₂ j₂ b,
        x+y ∈ (GridFace.edge i₃ j₃ e).carrier q → u x+u y=u (x+y)) ↔
      ((∀ s ∈ Set.Icc (0:ℝ) 1, U (s,0)=u (A s)) ∧
       (∀ t ∈ Set.Icc (0:ℝ) 1, U (0,t)= -u (-(B t))) ∧ CanonicalAtOrigin U) := by
  have hv' := FaceTriple.Valid.swap q _ _ _ hv
  obtain ⟨r₁,r₂,hred⟩ := triangle_edge_edge_canonical q hq i₂ j₂ i₁ j₁ i₃ j₃ d e h b hv' u hz
  refine ⟨r₁,r₂,?_⟩
  have hswap :
      (∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q, ∀ y ∈ triangle q i₂ j₂ b,
        x+y ∈ (GridFace.edge i₃ j₃ e).carrier q → u x+u y=u (x+y)) ↔
      (∀ y ∈ triangle q i₂ j₂ b, ∀ x ∈ (GridFace.edge i₁ j₁ d).carrier q,
        y+x ∈ (GridFace.edge i₃ j₃ e).carrier q → u y+u x=u (y+x)) := by
    constructor <;> intro he x hx y hy hxy
    · simpa only [add_comm] using he y hy x hx (by simpa only [add_comm] using hxy)
    · simpa only [add_comm] using he y hy x hx (by simpa only [add_comm] using hxy)
  exact hswap.trans hred

end Equivariant
