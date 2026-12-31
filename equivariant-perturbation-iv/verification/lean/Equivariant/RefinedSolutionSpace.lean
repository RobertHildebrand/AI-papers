import Equivariant.FiniteSampling

namespace Equivariant

lemma FaceSystem.Solution.zero {q : ℕ} (S : FaceSystem q) : S.Solution 0 := by
  refine ⟨continuous_const,?_,?_,?_⟩
  · intro x i j; rfl
  · intro x hx; rfl
  · intro k x hx y hy hxy; simp

lemma FaceSystem.Solution.add {q : ℕ} {S : FaceSystem q} {u v : Point → ℝ}
    (hu : S.Solution u) (hv : S.Solution v) : S.Solution (u+v) := by
  refine ⟨hu.1.add hv.1,?_,?_,?_⟩
  · intro x i j
    change u (x+((i:ℝ),(j:ℝ)))+v (x+((i:ℝ),(j:ℝ)))=u x+v x
    rw [hu.2.1 x i j,hv.2.1 x i j]
  · intro x hx
    change u x+v x=0
    rw [hu.2.2.1 x hx,hv.2.2.1 x hx,zero_add]
  · intro k x hx y hy hxy
    have h1 := hu.2.2.2 k x hx y hy hxy
    have h2 := hv.2.2.2 k x hx y hy hxy
    change (u x+v x)+(u y+v y)=u (x+y)+v (x+y)
    linarith

lemma FaceSystem.Solution.smul {q : ℕ} {S : FaceSystem q} {u : Point → ℝ}
    (hu : S.Solution u) (c : ℝ) : S.Solution (c • u) := by
  refine ⟨continuous_const.smul hu.1,?_,?_,?_⟩
  · intro x i j
    change c*u (x+((i:ℝ),(j:ℝ)))=c*u x
    rw [hu.2.1 x i j]
  · intro x hx
    change c*u x=0
    rw [hu.2.2.1 x hx,mul_zero]
  · intro k x hx y hy hxy
    change c*u x+c*u y=c*u (x+y)
    rw [←mul_add,hu.2.2.2 k x hx y hy hxy]

/-- Only the refined piecewise-affine solutions are placed in this finite
space. The unrestricted continuous solution space can be infinite-dimensional. -/
def refinedSolutionSpace {q : ℕ} (S : FaceSystem q) (m : ℕ) : Submodule ℝ (Point → ℝ) where
  carrier := {u | S.Solution u ∧ PiecewiseAffine (m*q) u}
  zero_mem' := ⟨FaceSystem.Solution.zero S,continuous_const,by intro i j b; exact ⟨0,0,0,by intro x hx; simp⟩⟩
  add_mem' := by intro u v hu hv; exact ⟨hu.1.add hv.1,hu.2.add hv.2⟩
  smul_mem' := by intro c u hu; exact ⟨hu.1.smul c,piecewiseAffine_smul _ u hu.2 c⟩

noncomputable def refinedSampling {q : ℕ} (S : FaceSystem q) (m : ℕ) :
    refinedSolutionSpace S m →ₗ[ℝ] ((Fin (m*q) × Fin (m*q)) → ℝ) :=
  (finiteGridRestriction (m*q)).comp (refinedSolutionSpace S m).subtype

theorem refinedSampling_injective {q : ℕ} (S : FaceSystem q) (m : ℕ) (hq : 0 < q) (hm : 0 < m) :
    Function.Injective (refinedSampling S m) := by
  intro u v he
  apply Subtype.ext
  exact finite_samples_determine_interpolant (m*q) (Nat.mul_pos hm hq) u v u.property.2 v.property.2
    u.property.1.2.1 v.property.1.2.1 he

/-- The refined solution space embeds in exactly (mq)^2 real coordinates.
This is independent of the external interval lemma. -/
theorem refinedSolutionSpace_finiteDimensional {q : ℕ} (S : FaceSystem q) (m : ℕ)
    (hq : 0 < q) (hm : 0 < m) : FiniteDimensional ℝ (refinedSolutionSpace S m) :=
  FiniteDimensional.of_injective (refinedSampling S m) (refinedSampling_injective S m hq hm)

/-- A numerical dimension bound for the refined space, not the original
infinite-dimensional continuous space. -/
theorem refinedSolutionSpace_finrank_le {q : ℕ} (S : FaceSystem q) (m : ℕ)
    (hq : 0 < q) (hm : 0 < m) : Module.finrank ℝ (refinedSolutionSpace S m) ≤ (m*q)^2 := by
  have h := LinearMap.finrank_le_finrank_of_injective (refinedSampling_injective S m hq hm)
  simpa only [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,pow_two] using h

/-- Triviality of the original continuous solution space is equivalent to
zero dimension of the refined space. This uses the finite-witness theorem,
not an assertion that every continuous solution is piecewise affine. -/
theorem continuous_solutions_zero_iff_refined_finrank_zero
    (interval : ConvexDomainIntervalLemma) (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m)
    (S : FaceSystem q) :
    (∀ u, S.Solution u → u=0) ↔ Module.finrank ℝ (refinedSolutionSpace S m)=0 := by
  letI := refinedSolutionSpace_finiteDimensional S m hq (by omega)
  rw [finrank_zero_iff_forall_zero]
  constructor
  · intro h u
    apply Subtype.ext
    exact h u u.property.1
  · intro h
    apply (finite_witness_detection_criterion interval q m hq hm S).mpr
    intro v hv hPL
    have hz : v=0 := congrArg Subtype.val (h ⟨v,hv,hPL⟩)
    rw [hz,map_zero]

end Equivariant
