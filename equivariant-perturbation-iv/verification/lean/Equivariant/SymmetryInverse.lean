import Equivariant.TriangleSymmetries

namespace Equivariant

def inverseTriangleSymmetry : Fin 6 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5

lemma triangleSymmetry_inverse (k : Fin 6) (x : Point) :
    triangleSymmetry k (triangleSymmetry (inverseTriangleSymmetry k) x)=x := by
  fin_cases k <;> ext <;> simp [inverseTriangleSymmetry,triangleSymmetry,swapPoint,mirrorPoint] <;> ring

lemma HasCanonicalVertex.of_symmetry {u : Point → ℝ} (k : Fin 6)
    (h : HasCanonicalVertex (u ∘ triangleSymmetry k)) : HasCanonicalVertex u := by
  have he : (u ∘ triangleSymmetry k) ∘ triangleSymmetry (inverseTriangleSymmetry k)=u := by
    funext x
    simp only [Function.comp_apply,triangleSymmetry_inverse]
  have h' := h.symmetry (inverseTriangleSymmetry k)
  rwa [he] at h'

end Equivariant
