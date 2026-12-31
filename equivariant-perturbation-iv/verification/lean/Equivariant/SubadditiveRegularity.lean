import Equivariant.FiniteGroupCriterion

namespace Equivariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subdivision extends a local linear upper bound for a subadditive
function to the whole vector space, with the same constant. -/
theorem local_subadditive_bound_global (u : E → ℝ) (h0 : u 0=0)
    (hsub : SubadditiveProfile u) (δ K : ℝ) (hδ : 0 < δ)
    (hlocal : ∀ x, ‖x‖ ≤ δ → u x ≤ K*‖x‖) : ∀ x, u x ≤ K*‖x‖ := by
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (‖x‖/δ))
  have hn1 : (1:ℝ)<n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnp : (0:ℝ)<n := by linarith
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt hnp
  let y := (n:ℝ)⁻¹ • x
  have hynorm : ‖y‖=(n:ℝ)⁻¹*‖x‖ := by simp [y,norm_smul,abs_of_pos hnp]
  have hsmall : ‖y‖ ≤ δ := by
    rw [hynorm,inv_mul_eq_div]
    apply (div_le_iff₀ hnp).mpr
    have hratio : ‖x‖/δ < n := lt_of_le_of_lt (le_max_right _ _) hn
    have he := (div_lt_iff₀ hδ).mp hratio
    nlinarith
  have hny : n • y=x := by simp [y,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,hn0]
  calc
    u x=u (n • y) := congrArg u hny.symm
    _ ≤ (n:ℝ)*u y := subadditive_nsmul_bound u h0 hsub y n
    _ ≤ (n:ℝ)*(K*‖y‖) := mul_le_mul_of_nonneg_left (hlocal y hsmall) hnp.le
    _ = K*‖x‖ := by rw [hynorm]; field_simp

/-- A global linear upper bound at zero controls every increment by
subadditivity, hence implies a global Lipschitz bound. -/
theorem subadditive_lipschitz (u : E → ℝ) (hsub : SubadditiveProfile u)
    (K : NNReal) (hbound : ∀ x, u x ≤ K*‖x‖) : LipschitzWith K u := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  have hxy := hsub y (x-y)
  have hyx := hsub x (y-x)
  have he1 : y+(x-y)=x := by abel
  have he2 : x+(y-x)=y := by abel
  rw [he1] at hxy
  rw [he2] at hyx
  have hb1 := hbound (x-y)
  have hb2 := hbound (y-x)
  rw [norm_sub_rev] at hb2
  constructor <;> linarith

theorem local_subadditive_lipschitz (u : E → ℝ) (h0 : u 0=0)
    (hsub : SubadditiveProfile u) (δ : ℝ) (hδ : 0 < δ)
    (K : NNReal) (hlocal : ∀ x, ‖x‖ ≤ δ → u x ≤ K*‖x‖) : LipschitzWith K u :=
  subadditive_lipschitz u hsub K (local_subadditive_bound_global u h0 hsub δ K hδ hlocal)

end Equivariant
