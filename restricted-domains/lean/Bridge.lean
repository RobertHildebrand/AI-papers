import FiniteMax
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {J : Type} [Fintype J]
theorem lattice_in_box {Q : J → ℕ} {A : Finset (J → ℝ)} (sub : A ⊆ rect Q)
    (z : J → ℤ) (h : vec z ∈ hull A) : vec z ∈ rect Q := by
  have hc (i : J) : 0 ≤ z i ∧ z i < (Q i:ℤ) := by
    let f : (J → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    have ha (x) (hx : x ∈ (A : Set (J → ℝ))) : 0 ≤ f x ∧ f x ≤ (Q i:ℝ)-1 := by
      obtain ⟨u,hu,rfl⟩ := (mem_rect _).mp (sub hx)
      change 0 ≤ (u i:ℝ) ∧ (u i:ℝ) ≤ (Q i:ℝ)-1
      exact ⟨by positivity,le_sub_iff_add_le.mpr (by exact_mod_cast hu i)⟩
    have u := (opt_hull _ f _ (fun x hx => (ha x hx).2)).1 _ h
    have l := (opt_hull _ (-f) 0 (fun x hx => neg_nonpos.mpr (ha x hx).1)).1 _ h
    change (z i:ℝ) ≤ (Q i:ℝ)-1 at u
    change -(z i:ℝ) ≤ 0 at l
    exact ⟨by exact_mod_cast neg_nonpos.mp l,by exact_mod_cast (show (z i:ℝ) < (Q i:ℝ) by linarith)⟩
  refine (mem_rect _).mpr ⟨fun i => (z i).toNat,fun i => ?_,?_⟩
  · have hi := hc i
    change (z i).toNat < Q i
    omega
  funext i
  change ((z i).toNat:ℝ) = (z i:ℝ)
  exact_mod_cast Int.toNat_of_nonneg (hc i).1

theorem exact_irred {Q : J → ℕ} {A : Finset (J → ℝ)} (sub : A ⊆ rect Q) (x : J → ℝ) :
    x ∈ irreducibles Q (hull A) ↔ (∃ z, vec z = x) ∧ x ∈ hull A ∧ NoStep (hull A) x := by
  rw [irreducibles,mem_filter]
  constructor
  · rintro ⟨hx,hh⟩
    obtain ⟨u,_,rfl⟩ := (mem_rect _).mp hx
    exact ⟨⟨fun i => u i,by ext i; simp [vec,emb]⟩,hh⟩
  rintro ⟨⟨z,rfl⟩,h⟩
  exact ⟨lattice_in_box sub z h.1,h⟩
end Grid
