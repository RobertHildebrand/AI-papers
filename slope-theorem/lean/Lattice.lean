import End
open Set
namespace Slope
abbrev Space (k : ℕ) := Fin k → ℝ

def lattice (k : ℕ) : AddSubgroup (Space k) where
  carrier := {x | ∀ i, ∃ z : ℤ, x i = (z : ℝ)}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨n,hn⟩ := hx i
    obtain ⟨m,hm⟩ := hy i
    exact ⟨n+m,by simp [hn,hm]⟩
  neg_mem' := by
    intro x hx i
    obtain ⟨n,hn⟩ := hx i
    exact ⟨-n,by simp [hn]⟩

theorem integerLattice {k : ℕ} {ι : Type} (b : Space k) (π : Space k → ℝ)
    (m : MinimalValid (lattice k) b π) (gen : Genuine π)
    (C : ι → Set (Space k)) (g : ι → Space k →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (cover : ∀ x, ∃ i, x ∈ C i) (lf : LocallyFinite C)
    (closed : ∀ i, IsClosed (C i)) (cv : ∀ i, Convex ℝ (C i))
    (full : ∀ i, (interior (C i)).Nonempty)
    (aff : ∀ i, ∀ x ∈ C i, π x = g i x + c i)
    (finite : (range g).Finite) (few : (range g).ncard ≤ k+1) :
    (range g).ncard = k+1 ∧ Facet (lattice k) b π ∧ Extreme (lattice k) b π :=
  kPlusOne _ _ _ (by simp [Space]) m gen C g c cover lf closed cv full aff finite few
#print axioms integerLattice
end Slope
