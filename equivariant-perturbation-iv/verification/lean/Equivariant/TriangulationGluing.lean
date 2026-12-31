import Equivariant.Gluing
import Equivariant.RefinedReconstruction
import Equivariant.MeshRefinement

namespace Equivariant

/-- Continuous compatible data on all coarse triangles assemble into a
global continuous function, and local refined affine formulas assemble
into global piecewise linearity on the refined triangulation. -/
theorem refined_triangle_gluing (q m : ℕ) (hq : 0 < q) (hm : 0 < m)
    (f : TriangleIndex → Point → ℝ)
    (hlocal : ∀ n, PiecewiseAffineOn (m*q) (indexedTriangle q n) (f n))
    (hagree : ∀ n k x, x ∈ indexedTriangle q n → x ∈ indexedTriangle q k →
      f n x = f k x) :
    ∃ g : Point → ℝ, PiecewiseAffine (m*q) g ∧
      (∀ n, Set.EqOn g (f n) (indexedTriangle q n)) ∧
      ∀ h : Point → ℝ, (∀ n, Set.EqOn h (f n) (indexedTriangle q n)) → h = g := by
  have hcover : ∀ x : Point, ∃ n, x ∈ indexedTriangle q n := by
    intro x
    obtain ⟨i,j,b,h⟩ := triangle_cover q hq x
    exact ⟨((i,j),b),h⟩
  obtain ⟨g,hg,hmatch,hunique⟩ := continuous_gluing (indexedTriangle q) f hcover
    (fun n => triangle_closed q hq n.1.1 n.1.2 n.2)
    (triangle_locallyFinite q hq) (fun n => (hlocal n).1) hagree
  refine ⟨g,⟨hg,?_⟩,hmatch,hunique⟩
  intro i j b
  obtain ⟨a,c,o,hsub⟩ := mesh_refines q m hq hm i j b
  obtain ⟨α,β,γ,haff⟩ := (hlocal ((a,c),o)).2 i j b hsub
  refine ⟨α,β,γ,?_⟩
  intro x hx
  rw [hmatch ((a,c),o) (hsub hx)]
  exact haff x hx

def shiftTriangleIndex (q : ℕ) (k l : ℤ) (n : TriangleIndex) : TriangleIndex :=
  ((n.1.1+(q:ℤ)*k,n.1.2+(q:ℤ)*l),n.2)

lemma triangle_integer_translate (q : ℕ) (hq : 0 < q) (k l : ℤ)
    (n : TriangleIndex) :
    Set.MapsTo (fun x : Point => x + ((k:ℝ),(l:ℝ)))
      (indexedTriangle q n) (indexedTriangle q (shiftTriangleIndex q k l n)) := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hk : (((q:ℤ)*k : ℤ):ℝ)/(q:ℝ) = k := by push_cast; field_simp
  have hl : (((q:ℤ)*l : ℤ):ℝ)/(q:ℝ) = l := by push_cast; field_simp
  intro x hx
  simpa only [indexedTriangle,shiftTriangleIndex,hk,hl] using
    (triangle_translate (k := (q:ℤ)*k) (l := (q:ℤ)*l) hx)

/-- Integer translation consistency of local assignments suffices for
periodicity of their global gluing. -/
theorem triangle_gluing_periodic (q : ℕ) (hq : 0 < q)
    (f : TriangleIndex → Point → ℝ) (g : Point → ℝ)
    (hmatch : ∀ n, Set.EqOn g (f n) (indexedTriangle q n))
    (hperiod : ∀ (k l : ℤ) n x, x ∈ indexedTriangle q n →
      f (shiftTriangleIndex q k l n) (x + ((k:ℝ),(l:ℝ))) = f n x) :
    Periodic g := by
  intro x k l
  obtain ⟨i,j,b,hx⟩ := triangle_cover q hq x
  let n : TriangleIndex := ((i,j),b)
  have hn : x ∈ indexedTriangle q n := hx
  rw [hmatch (shiftTriangleIndex q k l n) (triangle_integer_translate q hq k l n hn),
    hperiod k l n x hn, hmatch n hn]

end Equivariant
