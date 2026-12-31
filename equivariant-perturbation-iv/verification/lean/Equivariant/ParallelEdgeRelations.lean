import Equivariant.IntervalTransfer

namespace Equivariant

noncomputable def realCoordinate : ℝ ≃L[ℝ] Space 1 :=
  (show ℝ ≃ₗ[ℝ] Space 1 from
    { toFun := fun x _ => x
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := by intro f; funext i; fin_cases i; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

lemma affine_interval_zero (u : ℝ → ℝ) (g : ℝ →ₗ[ℝ] ℝ) (c A B : ℝ)
    (hAB : A < B) (haff : ∀ t ∈ Set.Icc A B, u t=g t+c)
    (hA : u A=0) (hB : u B=0) : ∀ t ∈ Set.Icc A B, u t=0 := by
  have hlinear (t : ℝ) : g t=t*g 1 := by
    simpa using g.map_smul t (1:ℝ)
  have ha := haff A ⟨le_rfl,hAB.le⟩
  have hb := haff B ⟨hAB.le,le_rfl⟩
  rw [hlinear] at ha hb
  have hg : g 1=0 := by nlinarith
  have hc : c=0 := by rw [hg] at ha; linarith
  intro t ht
  rw [haff t ht,hlinear,hg,hc,mul_zero,add_zero]

/-- Parallel-edge relations in their common one-dimensional coordinate.
The third interval is shifted so the spatial equation remains x+y=z.
Validity and zero endpoint values force all three profiles to be zero. -/
theorem parallel_profiles_zero (interval : ConvexDomainIntervalLemma)
    (a b c : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (δ : ℝ) (hv : ValidSets (Set.Icc (0:ℝ) 1) (Set.Icc (0:ℝ) 1) (Set.Icc (-δ) (1-δ)))
    (hadd : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      s+t ∈ Set.Icc (-δ) (1-δ) → a s+b t=c (s+t+δ))
    (ha0 : a 0=0) (ha1 : a 1=0) (hb0 : b 0=0) (hb1 : b 1=0)
    (hc0 : c 0=0) (hc1 : c 1=0) :
    (∀ s ∈ Set.Icc (0:ℝ) 1, a s=0) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, b t=0) ∧
    (∀ u ∈ Set.Icc (0:ℝ) 1, c u=0) := by
  have hi (A B : ℝ) (hAB : A<B) : (interior (Set.Icc A B)).Nonempty := by
    rw [interior_Icc]
    exact Set.nonempty_Ioo.mpr hAB
  obtain ⟨g,α,β,γ,hα,hβ,hγ⟩ := interval_on_convex_sets interval 1 realCoordinate
    a b (fun z => c (z+δ)) ha hb (hc.comp (continuous_id.add continuous_const))
    (Set.Icc (0:ℝ) 1) (Set.Icc (0:ℝ) 1) (Set.Icc (-δ) (1-δ))
    (convex_Icc _ _) (convex_Icc _ _) (convex_Icc _ _)
    (hi _ _ (by norm_num)) (hi _ _ (by norm_num)) (hi _ _ (by linarith)) hv hadd
  refine ⟨affine_interval_zero a g α 0 1 (by norm_num) hα ha0 ha1,
    affine_interval_zero b g β 0 1 (by norm_num) hβ hb0 hb1,?_⟩
  have hcz := affine_interval_zero (fun z => c (z+δ)) g γ (-δ) (1-δ)
    (by linarith) hγ (by simpa using hc0) (by simpa using hc1)
  intro u hu
  have h := hcz (u-δ) ⟨by linarith [hu.1],by linarith [hu.2]⟩
  simpa using h

end Equivariant
