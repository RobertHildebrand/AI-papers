import Cover
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {N J : Type} [Fintype N] [Fintype J]
set_option maxHeartbeats 1500000
theorem region_cover {A : Finset (N → ℝ)} (hn : A.Nonempty) (c : J → N → ℤ)
    {D : Set (J → ℝ)} (hc : Convex ℝ D) {t} (ht : t ∈ D) :
    ∃ F ∈ critical A c D, F ⊆ optimal A c t := by
  let I := {w : ↥A × ↥A // ∃ s ∈ D, evalObj c s w.1.val ≠ evalObj c s w.2.val}
  let a := fun i : I => fun j => form (vec (c j)) i.val.1.val - form (vec (c j)) i.val.2.val
  have e (u) (i : I) : side a 0 u i =
      evalObj c u i.val.1.val - evalObj c u i.val.2.val := by
    rw [param_form,param_form]
    change (∑ j, (form (vec (c j)) i.val.1.val - form (vec (c j)) i.val.2.val)*u j)+0 = _
    simp [sub_mul,sum_sub_distrib,form]
  have proper (i : I) : ∃ s ∈ D, side a 0 s i ≠ 0 := by
    obtain ⟨s,hs,h⟩ := i.property
    exact ⟨s,hs,by rw [e]; exact sub_ne_zero.mpr h⟩
  obtain ⟨u,hu,ne,sgn⟩ := avoid_walls hc proper univ ht
  obtain ⟨x,hx,hm⟩ := exists_max_image A (evalObj c u) hn
  obtain ⟨F,hF,he⟩ := stable_max hc hu hx hm (by
    intro y hy eq s hs
    by_contra h
    let i : I := ⟨(⟨y,hy⟩,⟨x,hx⟩),s,hs,h⟩
    exact ne i (mem_univ _) (by rw [e]; exact sub_eq_zero.mpr eq))
  refine ⟨F,hF,show F ⊆ optimal A c t from
    (show t ∈ region A c D F from ?_).2⟩
  rw [he]
  refine ⟨ht,Set.singleton_subset_iff.mpr ⟨gen_mem hx,(opt_hull _ _ _ ?_).1⟩⟩
  intro y hy
  by_contra! h
  let i : I := ⟨(⟨y,hy⟩,⟨x,hx⟩),t,ht,h.ne'⟩
  have hp : 0 < side a 0 t i := by rw [e]; exact sub_pos.mpr h
  have hr : side a 0 u i ≤ 0 := by rw [e];exact sub_nonpos.mpr (hm y hy)
  exact (sgn i hp.ne').not_ge (mul_nonpos_of_nonneg_of_nonpos hp.le hr)
end Grid
