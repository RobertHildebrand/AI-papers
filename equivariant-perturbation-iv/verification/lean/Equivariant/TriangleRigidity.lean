import Equivariant.Geometry

namespace Equivariant

/-- A signed translation taking the standard triangle into itself must be
the identity. Containment alone suffices; surjectivity is not needed.
This is the normalized geometric fact behind the cycle argument. -/
theorem triangle_signed_selfmap (s : ℝ) (d : Point)
    (hs : s = 1 ∨ s = -1)
    (h : ∀ x ∈ standardTriangle, s • x + d ∈ standardTriangle) :
    s = 1 ∧ d = 0 := by
  have h0 := h (0,0) (by norm_num [standardTriangle])
  have h1 := h (1,0) (by norm_num [standardTriangle])
  have h2 := h (0,1) (by norm_num [standardTriangle])
  rcases hs with hs | hs
  · subst s
    simp only [standardTriangle, Set.mem_ofPred_eq, Prod.smul_mk,
      Prod.fst_add, Prod.snd_add, smul_eq_mul] at h0 h1 h2
    have hd1 : d.1 = 0 := by linarith [h0.1, h0.2.1, h1.2.2]
    have hd2 : d.2 = 0 := by linarith [h0.1, h0.2.1, h1.2.2]
    exact ⟨rfl, Prod.ext hd1 hd2⟩
  · subst s
    simp only [standardTriangle, Set.mem_ofPred_eq, Prod.smul_mk,
      Prod.fst_add, Prod.snd_add, smul_eq_mul] at h0 h1 h2
    exfalso
    linarith [h0.2.2, h1.1, h2.2.1]

end Equivariant
