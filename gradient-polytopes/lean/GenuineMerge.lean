import Formula
noncomputable section
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : AddSubgroup V} {K : AddSubgroup ℝ}
  {b : V} {f : ℝ → ℝ} {g : V → ℝ} {β A : ℝ}

theorem mergeGenuine (F : Laws K β f) (gen : Genuine g) (pa : 0 < A) (pb : 0 < β) :
    Genuine (merge A β f g) := by
  rintro ⟨u,v⟩ h
  have pos := add_pos pa pb
  have eq (x : V) (t : ℝ) := (div_left_inj' pos.ne').mp
    (show (A * g (x+t • v) + β * f (A*g x+t*u-A*g (x+t • v))) / (A+β)
      = (A*g x + β*f (A*g x-A*g x))/(A+β) from h (A*g x,x) t)
  have le (x : V) (t : ℝ) : g (x+t • v) ≤ g x := by
    have e := eq x t
    rw [sub_self,F.zero,mul_zero,add_zero] at e
    apply le_of_mul_le_mul_left _ pa
    rw [← e]
    exact le_add_of_nonneg_right (mul_nonneg pb.le (F.nn _))
  have zv := gen v fun x t => le_antisymm (le x t) (by simpa using le (x+t • v) (-t))
  subst v
  by_cases hu : u = 0
  · simp [hu]
  have e := eq 0 (β/u)
  rw [smul_zero, add_zero,div_mul_cancel₀ _ hu,add_sub_cancel_left,F.one,sub_self,F.zero] at e
  linarith
end Slope
