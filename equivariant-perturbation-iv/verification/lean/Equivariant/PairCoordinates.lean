import Equivariant.Geometry

namespace Equivariant

/-- An explicit inverse coordinate map for any two independent planar
vectors. Keeping the inverse formula visible makes the grid arithmetic
usable without introducing a separate matrix library. -/
noncomputable def pairCoordinates (a b : Point)
    (hdet : a.1*b.2-a.2*b.1 ≠ 0) : Point ≃ₗ[ℝ] Point where
  toFun x := x.1 • a+x.2 • b
  invFun z := ((z.1*b.2-z.2*b.1)/(a.1*b.2-a.2*b.1),
    (a.1*z.2-a.2*z.1)/(a.1*b.2-a.2*b.1))
  left_inv := by
    intro x
    apply Prod.ext
    · change ((x.1*a.1+x.2*b.1)*b.2-(x.1*a.2+x.2*b.2)*b.1)/(a.1*b.2-a.2*b.1)=x.1
      apply (div_eq_iff hdet).mpr
      ring
    · change (a.1*(x.1*a.2+x.2*b.2)-a.2*(x.1*a.1+x.2*b.1))/(a.1*b.2-a.2*b.1)=x.2
      apply (div_eq_iff hdet).mpr
      ring
  right_inv := by
    intro z
    apply Prod.ext
    · change ((z.1*b.2-z.2*b.1)/(a.1*b.2-a.2*b.1))*a.1+
        ((a.1*z.2-a.2*z.1)/(a.1*b.2-a.2*b.1))*b.1=z.1
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
      apply (div_eq_iff hdet).mpr
      ring
    · change ((z.1*b.2-z.2*b.1)/(a.1*b.2-a.2*b.1))*a.2+
        ((a.1*z.2-a.2*z.1)/(a.1*b.2-a.2*b.1))*b.2=z.2
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
      apply (div_eq_iff hdet).mpr
      ring
  map_add' := by intro x y; simp [add_smul]; module
  map_smul' := by intro c x; simp [smul_smul,smul_add]

lemma pairCoordinates_apply (a b : Point) (hdet : a.1*b.2-a.2*b.1 ≠ 0) (x : Point) :
    pairCoordinates a b hdet x=x.1 • a+x.2 • b := rfl

lemma pairCoordinates_symm_apply (a b : Point) (hdet : a.1*b.2-a.2*b.1 ≠ 0) (z : Point) :
    (pairCoordinates a b hdet).symm z=
      ((z.1*b.2-z.2*b.1)/(a.1*b.2-a.2*b.1),
        (a.1*z.2-a.2*z.1)/(a.1*b.2-a.2*b.1)) := rfl

end Equivariant
