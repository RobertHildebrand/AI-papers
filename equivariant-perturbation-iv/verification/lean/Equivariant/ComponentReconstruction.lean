import Equivariant.SignedMove
import Equivariant.TransportUniqueness

namespace Equivariant

/-- On a connected family of triangle identifications, an arbitrary continuous
root function reconstructs to compatible continuous copies on every triangle.
Every signed identification is satisfied, independently of the paths chosen.
This theorem deals with interiors and boundaries of each triangle together;
agreement between distinct components is a separate gluing obligation. -/
theorem component_reconstruction {ι : Type*} (K : ι → Set Point)
    (r : ι → ι → Prop) (root : ι)
    (hedge : ∀ i j, r i j → ∃ g : SignedMove, g.apply '' K i=K j)
    (hconnected : ∀ i, Relation.EqvGen r root i)
    (L : Point ≃ₗ[ℝ] Point) (v : Point)
    (hroot : K root=(fun y => v+L y) '' standardTriangle)
    (u : Point → ℝ) (hu : ContinuousOn u (K root)) :
    ∃ f : ι → Point → ℝ,
      (∀ i, ContinuousOn (f i) (K i)) ∧ f root=u ∧
      (∀ i j (g : SignedMove), g.apply '' K i=K j →
        ∀ y ∈ K i, f j (g.apply y)=g.sign*f i y) := by
  classical
  have hex : ∀ i, ∃ g : SignedMove, g.apply '' K root=K i :=
    fun i => path_signed_transport K r hedge (hconnected i)
  choose g hg using hex
  let f : ι → Point → ℝ := fun i => (g i).copy u
  have hinto : ∀ i x, x ∈ (fun y => v+L y) '' standardTriangle → (g i).apply x ∈ K i := by
    intro i x hx
    rw [←hg i]
    exact ⟨x,hroot.symm ▸ hx,rfl⟩
  have honto : ∀ i y, y ∈ K i →
      ∃ x ∈ (fun z => v+L z) '' standardTriangle, (g i).apply x=y := by
    intro i y hy
    rw [←hg i,hroot] at hy
    exact hy
  refine ⟨f,fun i => (g i).copy_continuousOn u (K root) (K i) hu (hg i),?_,?_⟩
  · have hsmap : ∀ x ∈ (fun y => v+L y) '' standardTriangle,
        (g root).sign • x+(g root).shift ∈ (fun y => v+L y) '' standardTriangle := by
      intro x hx
      rw [←hroot]
      exact hinto root x hx
    obtain ⟨hs,hd⟩ := affine_triangle_signed_selfmap L v (g root).sign (g root).shift
      (g root).sign_cases hsmap
    funext x
    have he := (g root).copy_apply u x
    simpa only [SignedMove.apply,hs,hd,one_smul,add_zero,one_mul] using he
  · intro i j e he y hy
    apply root_copies_satisfy_edge L v (K i) (K j)
      (g i).sign (g j).sign e.sign (g i).shift (g j).shift e.shift
      (g i).sign_cases (g j).sign_cases e.sign_cases
      (hinto i) (honto i) (honto j) ?_ u (f i) (f j) ?_ ?_ y hy
    · intro z hz
      rw [←he]
      exact ⟨z,hz,rfl⟩
    · intro x _
      exact (g i).copy_apply u x
    · intro x _
      exact (g j).copy_apply u x

end Equivariant
