import Equivariant.PairCoordinates
import Equivariant.UnimodularNormalization
import Equivariant.EdgeGeometry

namespace Equivariant

lemma edgeVector_integer (d : EdgeDirection) : edgeVector d=integerPoint (integerEdgeVector d) := by
  cases d <;> norm_num [edgeVector,integerPoint,integerEdgeVector]

lemma edgeVector_determinant (d e : EdgeDirection) (h : d ≠ e) :
    (edgeVector d).1*(edgeVector e).2-(edgeVector d).2*(edgeVector e).1 ≠ 0 := by
  cases d <;> cases e <;> simp_all [edgeVector]

noncomputable def edgeSumChart (p : ℤ × ℤ) (d e : EdgeDirection) (h : d ≠ e) :
    Point ≃ᵃ[ℝ] Point :=
  (pairCoordinates (edgeVector d) (edgeVector e) (edgeVector_determinant d e h)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Point (integerPoint p))

lemma edgeSumChart_apply (p : ℤ × ℤ) (d e : EdgeDirection) (h : d ≠ e) (x : Point) :
    edgeSumChart p d e h x=integerPoint p+x.1 • edgeVector d+x.2 • edgeVector e := by
  change integerPoint p+(x.1 • edgeVector d+x.2 • edgeVector e)=_
  abel

noncomputable def unitTriangleChart (i j : ℤ) (b : Bool) : Point ≃ᵃ[ℝ] Point :=
  (LinearEquiv.smulOfNeZero ℝ Point (if b then 1 else -1)
    (by cases b <;> norm_num)).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ Point (integerPoint (i,j)))

lemma unitTriangleChart_apply (i j : ℤ) (b : Bool) (x : Point) :
    unitTriangleChart i j b x=
      ((i:ℝ)+(if b then 1 else -1)*x.1,(j:ℝ)+(if b then 1 else -1)*x.2) := rfl

lemma unitTriangleChart_vertices (i j : ℤ) (b : Bool) :
    ∀ v ∈ ({(0,0),(1,0),(0,1)} : Set Point),
      ∃ z : ℤ × ℤ, unitTriangleChart i j b v=integerPoint z := by
  intro v hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨(i,j),by simp [unitTriangleChart_apply,integerPoint,sub_eq_add_neg]⟩
  · cases b
    · exact ⟨(i-1,j),by simp [unitTriangleChart_apply,integerPoint,sub_eq_add_neg]⟩
    · exact ⟨(i+1,j),by simp [unitTriangleChart_apply,integerPoint,sub_eq_add_neg]⟩
  · cases b
    · exact ⟨(i,j-1),by simp [unitTriangleChart_apply,integerPoint,sub_eq_add_neg]⟩
    · exact ⟨(i,j+1),by simp [unitTriangleChart_apply,integerPoint,sub_eq_add_neg]⟩

lemma unitTriangleChart_scale (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool) (v : Point) :
    (q:ℝ) • (((i:ℝ)+(if b then 1 else -1)*v.1)/q,
      ((j:ℝ)+(if b then 1 else -1)*v.2)/q)=unitTriangleChart i j b v := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  ext <;> simp [unitTriangleChart_apply] <;> field_simp

lemma edgeSumChart_scale (q : ℕ) (hq : 0 < q) (i₁ j₁ i₂ j₂ : ℤ)
    (d e : EdgeDirection) (h : d ≠ e) (s t : ℝ) :
    (q:ℝ) • (edgePoint q i₁ j₁ d s+edgePoint q i₂ j₂ e t)=
      edgeSumChart (i₁+i₂,j₁+j₂) d e h (s,t) := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  rw [edgeSumChart_apply]
  ext <;> simp [edgePoint,integerPoint,smul_add,smul_smul] <;> field_simp <;> ring

/-- Validity alone puts the inverse triangle inside the unit square.
The affine charts here use coordinates scaled by q, hence integer origins
and a unimodular primitive basis. -/
lemma two_edge_triangle_square (q : ℕ) (hq : 0 < q)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d e : EdgeDirection) (h : d ≠ e) (b : Bool)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.edge i₂ j₂ e) (.triangle i₃ j₃ b)).Valid q) :
    ∀ z ∈ unitTriangleChart i₃ j₃ b '' standardTriangle,
      ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1,
        edgeSumChart (i₁+i₂,j₁+j₂) d e h (s,t)=z := by
  rintro z ⟨v,hvT,rfl⟩
  let w : Point := (((i₃:ℝ)+(if b then 1 else -1)*v.1)/q,
    ((j₃:ℝ)+(if b then 1 else -1)*v.2)/q)
  have hw : w ∈ triangle q i₃ j₃ b := ⟨v,hvT,rfl⟩
  obtain ⟨x,⟨s,hs,rfl⟩,y,⟨t,ht,rfl⟩,he⟩ := hv.2.2 w hw
  refine ⟨s,hs,t,ht,?_⟩
  rw [←edgeSumChart_scale q hq]
  change (q:ℝ) • (edgePoint q i₁ j₁ d s+edgePoint q i₂ j₂ e t)=_
  change edgePoint q i₁ j₁ d s+edgePoint q i₂ j₂ e t=w at he
  rw [he]
  exact unitTriangleChart_scale q hq i₃ j₃ b v

/-- Complete geometric normalization for a valid two-edge--triangle
relation: in its unique edge coordinates the whole triangle becomes T
after optional reversals of the edge parameters. -/
theorem two_edge_triangle_normalization (q : ℕ) (hq : 0 < q)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (d e : EdgeDirection) (h : d ≠ e) (b : Bool)
    (hv : (FaceTriple.mk (.edge i₁ j₁ d) (.edge i₂ j₂ e) (.triangle i₃ j₃ b)).Valid q) :
    ∃ missing : SquareCorner,
      squareFlip missing '' ((edgeSumChart (i₁+i₂,j₁+j₂) d e h).symm ''
        (unitTriangleChart i₃ j₃ b '' standardTriangle))=standardTriangle := by
  apply unimodular_triangle_normalization (integerEdgeVector d) (integerEdgeVector e)
    (i₁+i₂,j₁+j₂) (primitive_pair_unimodular d e h)
    (edgeSumChart (i₁+i₂,j₁+j₂) d e h) (unitTriangleChart i₃ j₃ b)
  · intro x
    rw [edgeSumChart_apply,edgeVector_integer,edgeVector_integer]
  · exact unitTriangleChart_vertices i₃ j₃ b
  · exact two_edge_triangle_square q hq _ _ _ _ _ _ d e h b hv

end Equivariant
