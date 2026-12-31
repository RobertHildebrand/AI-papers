import Equivariant.FilteredTriangleAgreement
import Equivariant.CanonicalCongruence

namespace Equivariant

lemma trianglePoint_integer_translate (q : ℕ) (hq : 0 < q) (k l : ℤ)
    (n : TriangleIndex) (x : Point) :
    trianglePoint q (shiftTriangleIndex q k l n).1.1 (shiftTriangleIndex q k l n).1.2
      (shiftTriangleIndex q k l n).2 x=trianglePoint q n.1.1 n.1.2 n.2 x+((k:ℝ),(l:ℝ)) := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  ext <;> simp [trianglePoint,shiftTriangleIndex] <;> field_simp <;> ring

/-- Local uniqueness forces translation compatibility of the reconstructed
triangles whenever the original profile is periodic. -/
theorem filtered_triangle_periodic_assignment (m q : ℕ) (hq : 0 < q)
    (s : ℝ) (u : Point → ℝ) (hu : Periodic u) (f : TriangleIndex → Point → ℝ)
    (hcanon : ∀ n : TriangleIndex, HasCanonicalVertex (u ∘ trianglePoint q n.1.1 n.1.2 n.2))
    (hFB : ∀ n, FilteredBoundary m s (u ∘ trianglePoint q n.1.1 n.1.2 n.2)
      (f n ∘ trianglePoint q n.1.1 n.1.2 n.2))
    (hP : ∀ n, PreservesCanonical (u ∘ trianglePoint q n.1.1 n.1.2 n.2)
      (f n ∘ trianglePoint q n.1.1 n.1.2 n.2)) :
    ∀ (k l : ℤ) n x, x ∈ indexedTriangle q n →
      f (shiftTriangleIndex q k l n) (x+((k:ℝ),(l:ℝ)))=f n x := by
  intro k l n x hx
  let N := shiftTriangleIndex q k l n
  have hsource : u ∘ trianglePoint q N.1.1 N.1.2 N.2=u ∘ trianglePoint q n.1.1 n.1.2 n.2 := by
    funext y
    change u (trianglePoint q (shiftTriangleIndex q k l n).1.1
      (shiftTriangleIndex q k l n).1.2 (shiftTriangleIndex q k l n).2 y)=_
    rw [trianglePoint_integer_translate q hq,hu]
    rfl
  have hFB' := hFB N
  have hP' := hP N
  rw [hsource] at hFB' hP'
  have he := filtered_canonical_unique (hcanon n) hFB' (hFB n) hP' (hP n)
  obtain ⟨y,hy,rfl⟩ := hx
  have hval := he hy
  dsimp only [Function.comp_apply,N] at hval
  rw [trianglePoint_integer_translate q hq] at hval
  exact hval

end Equivariant
