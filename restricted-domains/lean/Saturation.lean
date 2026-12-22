import Blocks
open Finset Submodule
open scoped Classical
noncomputable section
namespace Grid
variable {J : Type} [Fintype J] {m : J → ℕ} {l : J → List ℕ}

theorem block_profile (o : J) (h : ∀ i, (l i).sum = m i ∧ (0 < m i → 1 ∈ l i))
    (hp : ∀ i ∈ sl o, 0 < m i) : Profile (mat l) o m := by
  have hu (i) (hi : i ∈ sl o) : 1 ∈ l i := (h i).2 (hp i hi)
  have hw (i) : weight (mat l i) = m i := (mat_weight l i).trans (h i).1
  refine ⟨mat_rank l _ hu,?_,⟨mat l o,by simp,hw o⟩,?_⟩
  · intro t
    let r := (sl o).filter fun j => m j ≤ t
    suffices shortSpace (rows (mat l) (sl o)) t = rows (mat l) r by
      rw [this]
      exact mat_rank l r (fun i hi => hu i (mem_filter.mp hi).1)
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨z,rfl,hz,hwt⟩
      rw [rows,Set.image_eq_range,mem_span_range_iff_exists_fun] at hz
      obtain ⟨a,ha⟩ := hz
      rw [← ha]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : a i = 0
      · rw [hi,zero_smul]; exact zero_mem _
      apply Submodule.smul_mem
      apply row_mem
      refine mem_filter.mpr ⟨i.property,?_⟩
      obtain ⟨e,he⟩ := List.mem_iff_get.mp (hu i i.property)
      have hv := (congrFun ha ⟨i,e⟩).symm.trans (component l a i e)
      rw [he] at hv
      have hv' : (z ⟨i,e⟩:ℝ) = a i := by simpa [vec] using hv
      have hn : z ⟨i,e⟩ ≠ 0 := by intro hh; rw [hh,Int.cast_zero] at hv'; exact hi hv'.symm
      rw [← (h i).1,← list_total]
      refine le_trans ?_ ((subtotal l z i).trans hwt)
      apply sum_le_sum
      intro k _
      have hk := (congrFun ha ⟨i,k⟩).symm.trans (component l a i k)
      rw [← hv'] at hk
      unfold vec at hk
      have eq : z ⟨i,k⟩ = z ⟨i,e⟩ * ((l i).get k:ℤ) := by exact_mod_cast hk
      rw [eq,Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hn)
    · apply row_sub
      intro i hi
      obtain ⟨hi,hle⟩ := mem_filter.mp hi
      exact subset_span ⟨mat l i,rfl,row_mem hi,(hw i).le.trans hle⟩
  · intro z hz
    rw [rows,Set.image_eq_range,mem_span_range_iff_exists_fun] at hz
    obtain ⟨a,ha⟩ := hz
    rw [← (h o).1,← list_total]
    refine le_trans ?_ (subtotal l z o)
    apply sum_le_sum
    intro k _
    have e := congrFun ha (⟨o,k⟩ : Col l)
    rw [sum_apply,sum_eq_zero] at e
    · have he : (z ⟨o,k⟩:ℝ) = ((l o).get k:ℝ) := by
        apply sub_eq_zero.mp
        simpa [vec,mat] using e.symm
      have eq : z ⟨o,k⟩ = ((l o).get k:ℤ) := by exact_mod_cast he
      rw [eq,Int.natAbs_natCast]
    · intro i _
      simp [vec,mat,(mem_erase.mp i.property).1]
end Grid
