import Wall
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {N : Type}
abbrev Obj (N : Type) := (N → ℝ) →ₗ[ℝ] ℝ
def topSet (A : Finset (N → ℝ)) (f : Obj N) (x : N → ℝ) :=
  A.filter fun y => f y = f x

theorem first_contact (A : Finset (N → ℝ)) (f g : Obj N) {x : N → ℝ}
    (he : ∃ y ∈ A, g x < g y)
    (hz : ∀ y ∈ A, g y = g x → f y ≤ f x)
    (hl : ∀ y ∈ A, g x < g y → ∀ z ∈ A, g z < g x →
      (f z - f x)*(g y - g x) ≤ (f x - f y)*(g x - g z)) :
    ∃ r : ℝ, (∀ z ∈ A, (f+r • g) z ≤ (f+r • g) x) ∧
      ∃ y ∈ A, g x < g y ∧ (f+r • g) y = (f+r • g) x := by
  let S := A.filter fun y => g x < g y
  have hn : S.Nonempty := by
    obtain ⟨y,hy,h⟩ := he
    exact ⟨y,mem_filter.mpr ⟨hy,h⟩⟩
  obtain ⟨y,hy,hmin⟩ := exists_min_image S (fun y => (f x-f y)/(g y-g x)) hn
  obtain ⟨ha,hg⟩ := mem_filter.mp hy
  let r := (f x-f y)/(g y-g x)
  have hr : r*(g y-g x) = f x-f y := div_mul_cancel₀ _ (sub_pos.mpr hg).ne'
  refine ⟨r,?_,y,ha,hg,?_⟩
  · intro z hz'
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rcases lt_trichotomy (g z) (g x) with h|h|h
    · have a : (f z-f x)/(g x-g z) ≤ r := by
        exact (div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr hg)).mpr (hl y ha hg z hz' h)
      linarith [(div_le_iff₀ (sub_pos.mpr h)).mp a]
    · rw [h]; linarith [hz z hz' h]
    · have a : r ≤ (f x-f z)/(g z-g x) := hmin z (mem_filter.mpr ⟨hz',h⟩)
      linarith [(le_div_iff₀ (sub_pos.mpr h)).mp a]
  · simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    linarith
end Grid
