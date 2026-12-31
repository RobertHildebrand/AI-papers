import Equivariant.Geometry
import Equivariant.UnimodularCoordinates

namespace Equivariant

lemma standardTriangle_convex : Convex ℝ standardTriangle := by
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),?_⟩
  dsimp
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2.2),
    mul_nonneg hb (sub_nonneg.mpr hy.2.2)]

lemma standardTriangle_hull :
    standardTriangle=convexHull ℝ ({(0,0),(1,0),(0,1)} : Set Point) := by
  apply Set.Subset.antisymm
  · intro x hx
    let w : Fin 3 → ℝ := ![1-x.1-x.2,x.1,x.2]
    let v : Fin 3 → Point := ![(0,0),(1,0),(0,1)]
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i <;> dsimp [w] <;> linarith [hx.1,hx.2.1,hx.2.2]
    have hw1 : ∑ i : Fin 3, w i=1 := by simp [w,Fin.sum_univ_succ]
    have hv : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        v i ∈ convexHull ℝ ({(0,0),(1,0),(0,1)} : Set Point) := by
      intro i _
      apply subset_convexHull
      fin_cases i <;> simp [v]
    have h := (convex_convexHull ℝ ({(0,0),(1,0),(0,1)} : Set Point)).sum_mem hw hw1 hv
    have he : (∑ i : Fin 3, w i • v i)=x := by
      ext <;> simp [w,v,Fin.sum_univ_succ]
    simpa only [he] using h
  · apply convexHull_min _ standardTriangle_convex
    intro x hx
    rcases hx with rfl | rfl | rfl <;> norm_num [standardTriangle]

/-- Every affine image of the standard triangle is the convex hull of
its three vertex images. -/
theorem affine_triangle_hull (F : Point →ᵃ[ℝ] Point) :
    F '' standardTriangle=convexHull ℝ ({F (0,0),F (1,0),F (0,1)} : Set Point) := by
  rw [standardTriangle_hull,F.image_convexHull]
  congr 1
  simp

/-- Coordinates of the square's four corners. -/
def cornerPoint (c : SquareCorner) : Point :=
  (if c.1 then 1 else 0,if c.2 then 1 else 0)

lemma cornerPoint_injective : Function.Injective cornerPoint := by
  intro a b h
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> norm_num [cornerPoint] at *

lemma unit_square_corner (x : Point)
    (h : (x.1=0 ∨ x.1=1) ∧ (x.2=0 ∨ x.2=1)) :
    ∃ c : SquareCorner, cornerPoint c=x := by
  rcases h with ⟨h1,h2⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact ⟨(false,false),Prod.ext h1.symm h2.symm⟩
  · exact ⟨(false,true),Prod.ext h1.symm h2.symm⟩
  · exact ⟨(true,false),Prod.ext h1.symm h2.symm⟩
  · exact ⟨(true,true),Prod.ext h1.symm h2.symm⟩

/-- Coordinate reversals are genuine affine maps, so they commute with
convex hulls rather than merely moving the vertices correctly. -/
def squareFlip (missing : SquareCorner) : Point →ᵃ[ℝ] Point where
  toFun x := (if missing.1 then x.1 else 1-x.1,if missing.2 then x.2 else 1-x.2)
  linear :=
    { toFun x := (if missing.1 then x.1 else -x.1,if missing.2 then x.2 else -x.2)
      map_add' := by intro x y; rcases missing with ⟨a,b⟩; cases a <;> cases b <;> ext <;> simp [add_comm]
      map_smul' := by intro c x; rcases missing with ⟨a,b⟩; cases a <;> cases b <;> ext <;> simp }
  map_vadd' := by
    intro x y
    rcases missing with ⟨a,b⟩
    cases a <;> cases b <;> ext <;> simp <;> ring

lemma squareFlip_corner (missing c : SquareCorner) :
    squareFlip missing (cornerPoint c)=cornerPoint (cornerFlip missing c) := by
  rcases missing with ⟨a,b⟩
  rcases c with ⟨d,e⟩
  cases a <;> cases b <;> cases d <;> cases e <;> norm_num [squareFlip,cornerPoint,cornerFlip]

lemma squareFlip_involution (missing : SquareCorner) (x : Point) :
    squareFlip missing (squareFlip missing x)=x := by
  rcases missing with ⟨a,b⟩
  cases a <;> cases b <;> ext <;> simp [squareFlip]

end Equivariant
