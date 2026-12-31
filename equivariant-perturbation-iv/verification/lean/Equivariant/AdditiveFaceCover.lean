import Equivariant.FacetApplication

namespace Equivariant

/-- Concrete geometric data sufficient for the functional presentation:
all selected faces are additive, and every additive pair is an integer
translate of a pair in one of the selected relations. Finiteness is supplied
by FaceSystem.count. This structure does not assert that a cover exists. -/
structure FaceSystem.AdditiveFaceCover {q : ℕ} (S : FaceSystem q) (π : Point → ℝ) : Prop where
  additive : ∀ k, ∀ x ∈ (S.relation k).first.carrier q,
    ∀ y ∈ (S.relation k).second.carrier q, x+y ∈ (S.relation k).third.carrier q → π x+π y=π (x+y)
  covers : ∀ x y, π x+π y=π (x+y) → ∃ k, ∃ a ∈ (S.relation k).first.carrier q,
    ∃ b ∈ (S.relation k).second.carrier q, a+b ∈ (S.relation k).third.carrier q ∧
    ∃ i j l n : ℤ, x=a+((i:ℝ),(j:ℝ)) ∧ y=b+((l:ℝ),(n:ℝ))

/-- The exact additivity-presentation interface follows from a finite
geometric cover; its quantification over every periodic perturbation is
proved here rather than included in the geometric hypothesis. -/
theorem FaceSystem.AdditiveFaceCover.exact {q : ℕ} {S : FaceSystem q} {π : Point → ℝ}
    (h : S.AdditiveFaceCover π) : S.ExactAdditivityPresentation π := by
  intro u hu
  constructor
  · intro hfaces x y hxy
    obtain ⟨k,a,ha,b,hb,hab,i,j,l,n,rfl,rfl⟩ := h.covers x y hxy
    have hsum : (a+((i:ℝ),(j:ℝ)))+(b+((l:ℝ),(n:ℝ)))=
        (a+b)+(((i+l:ℤ):ℝ),((j+n:ℤ):ℝ)) := by
      ext <;> simp <;> ring
    rw [hsum,hu a i j,hu b l n,hu (a+b) (i+l) (j+n)]
    exact hfaces k a ha b hb hab
  · intro hadd k x hx y hy hxy
    exact hadd x y (h.additive k x hx y hy hxy)

end Equivariant
