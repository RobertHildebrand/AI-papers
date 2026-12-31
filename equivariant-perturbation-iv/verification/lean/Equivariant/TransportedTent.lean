import Equivariant.ScaledTent
import Equivariant.GridArithmetic

namespace Equivariant

/-- Signed transport preserves every local-witness property needed in the
free-interior construction, including the precise refined grid. -/
theorem transport_local_witness (q m : ℕ) (hm : 0 < m)
    (S K : Set Point) (g : SignedMove) (hg : OnGrid q g.shift)
    (hmap : g.apply '' S=K) (u : Point → ℝ)
    (hu : PiecewiseAffine (m*q) u) (hz : ∀ x, OnGrid q x → u x=0)
    (hout : ∀ x, x ∉ S → u x=0)
    (hpeak : ∃ z, OnGrid (m*q) z ∧ u z ≠ 0) :
    ∃ v : Point → ℝ, PiecewiseAffine (m*q) v ∧
      (∀ x, OnGrid q x → v x=0) ∧ (∀ x, x ∉ K → v x=0) ∧
      (∀ x ∈ frontier K, v x=0) ∧ ∃ z, OnGrid (m*q) z ∧ v z ≠ 0 := by
  have hv : PiecewiseAffine (m*q) (g.copy u) := by
    exact piecewiseAffine_signed_copy hm u hu g.inverse.shift (g.grid_inverse_shift hg)
      g.sign g.sign_cases
  have hvz : ∀ x, OnGrid q x → g.copy u x=0 := by
    intro x hx
    unfold SignedMove.copy
    rw [hz _ (g.inverse.grid_apply (g.grid_inverse_shift hg) hx),mul_zero]
  have hvo : ∀ x, x ∉ K → g.copy u x=0 := by
    intro x hx
    have hi : g.inverse.apply x ∉ S := by
      intro hi
      apply hx
      rw [←hmap]
      exact ⟨g.inverse.apply x,hi,g.apply_inverse x⟩
    unfold SignedMove.copy
    rw [hout _ hi,mul_zero]
  obtain ⟨z,hzg,hzu⟩ := hpeak
  refine ⟨g.copy u,hv,hvz,hvo,continuous_zero_frontier _ hv.1 _ hvo,
    g.apply z,g.grid_apply (grid_refine hm hg) hzg,?_⟩
  rw [g.copy_apply]
  exact mul_ne_zero (by rcases g.sign_cases with h | h <;> rw [h] <;> norm_num) hzu

noncomputable def triangleMove (q : ℕ) (i j : ℤ) (b : Bool) : SignedMove :=
  ⟨if b then 1 else -1,((i:ℝ)/q,(j:ℝ)/q),by cases b <;> simp⟩

lemma triangleMove_image (q : ℕ) (i j : ℤ) (b : Bool) :
    (triangleMove q i j b).apply '' triangle q 0 0 true=triangle q i j b := by
  unfold triangle
  rw [Set.image_image]
  congr 1
  funext x
  cases b <;> ext <;> simp [triangleMove,SignedMove.apply] <;> ring

/-- Every actual coarse triangle has a globally continuous refined tent,
zero at every coarse grid point and along its boundary, with a nonzero
refined-grid sample. Component compatibility and periodic assembly remain
separate obligations; this theorem supplies the required local building block. -/
theorem coarse_triangle_tent (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (i j : ℤ) (b : Bool) :
    ∃ v : Point → ℝ, PiecewiseAffine (m*q) v ∧
      (∀ x, OnGrid q x → v x=0) ∧
      (∀ x, x ∉ triangle q i j b → v x=0) ∧
      (∀ x ∈ frontier (triangle q i j b), v x=0) ∧
      ∃ z, OnGrid (m*q) z ∧ v z ≠ 0 := by
  obtain ⟨u,hu,hz,hout,_,z,hzg,hzu⟩ := coarse_origin_tent q m hq hm
  exact transport_local_witness q m (by omega) _ _ (triangleMove q i j b)
    ⟨i,j,rfl⟩ (triangleMove_image q i j b) u hu hz hout ⟨z,hzg,by rw [hzu]; norm_num⟩

end Equivariant
