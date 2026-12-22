import Chambers
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {T N E : Type} [Fintype T] [Fintype N] [Fintype E]
def changes (w : E → N → ℝ) (c : T → N → ℤ) (D : Set (T → ℝ)) :=
  univ.filter fun i => ∃ t ∈ D, ∃ u ∈ D, evalObj c t (w i)*evalObj c u (w i) < 0

theorem exact_zonotope (x : N → ℝ) (w : E → N → ℝ) (c : T → N → ℤ)
    {D : Set (T → ℝ)} (hd : Convex ℝ D) :
    let L := changes w c D
    let a := fun i : ↥L => fun j => form (vec (c j)) (w i)
    (criticalRegions (zpts x w) c D).ncard = (signs a 0 D).card := by
  intro L a
  have e (t) (i : ↥L) : side a 0 t i = evalObj c t (w i) := by
    rw [param_form]
    exact add_zero _
  have hc : Convex ℝ (id '' D) := by simpa using hd
  have proper (i : ↥L) : ∃ y ∈ id '' D, side a 0 y i ≠ 0 := by
    obtain ⟨t,ht,u,_,h⟩ := (mem_filter.mp i.property).2
    exact ⟨t,⟨t,ht,rfl⟩,by rw [e];exact left_ne_zero_of_mul h.ne⟩
  have walls (t) (ht : t ∈ D) (u) (hu : u ∈ D) :
      (∃ j, evalObj c t (w j)*evalObj c u (w j) < 0) ↔
      ∃ i, side a 0 (id t) i * side a 0 (id u) i < 0 := by
    constructor
    · rintro ⟨j,h⟩
      exact ⟨⟨j,mem_filter.mpr ⟨mem_univ _,t,ht,u,hu,h⟩⟩,by rw [e,e];exact h⟩
    · rintro ⟨i,h⟩
      rw [e,e] at h
      exact ⟨i.val,h⟩
  simpa only [Set.image_id] using chamber_count x w c id hd hc proper walls
end Grid
