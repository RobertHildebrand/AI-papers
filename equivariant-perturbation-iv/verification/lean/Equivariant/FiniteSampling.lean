import Equivariant.FiniteWitness
import Equivariant.FiniteGridQuotient
import Equivariant.InterpolationUniqueness

namespace Equivariant

/-- The actual finite vector of r^2 nodal values in one fundamental square. -/
noncomputable def finiteGridRestriction (r : ℕ) : (Point → ℝ) →ₗ[ℝ] ((Fin r × Fin r) → ℝ) where
  toFun u a := u (finiteGridPoint r a)
  map_add' := by intro u v; rfl
  map_smul' := by intro c u; rfl

lemma periodic_zero_grid_iff_finite (r : ℕ) (hr : 0 < r) (u : Point → ℝ) (hu : Periodic u) :
    (∀ x, OnGrid r x → u x=0) ↔ finiteGridRestriction r u=0 := by
  constructor
  · intro hz
    funext a
    exact hz _ (finiteGridPoint_onGrid r a)
  · intro hz x hx
    obtain ⟨i,j,rfl⟩ := hx
    obtain ⟨a,ha⟩ := integer_division_representative r hr i
    obtain ⟨b,hb⟩ := integer_division_representative r hr j
    have he : ((i:ℝ)/r,(j:ℝ)/r)=finiteGridPoint r (a,b)+(((i/(r:ℤ):ℤ):ℝ),((j/(r:ℤ):ℤ):ℝ)) := by
      ext <;> dsimp [finiteGridPoint] <;> linarith
    rw [he,hu]
    exact congrFun hz (a,b)

/-- Two periodic interpolants with the same finite sample vector coincide. -/
theorem finite_samples_determine_interpolant (r : ℕ) (hr : 0 < r) (u v : Point → ℝ)
    (hu : PiecewiseAffine r u) (hv : PiecewiseAffine r v) (hup : Periodic u) (hvp : Periodic v)
    (hsamples : finiteGridRestriction r u=finiteGridRestriction r v) : u=v := by
  have hp : Periodic (fun x => u x-v x) := by
    intro x i j
    dsimp only
    rw [hup x i j,hvp x i j]
  have hs : finiteGridRestriction r (fun x => u x-v x)=0 := by
    change finiteGridRestriction r (u-v)=0
    rw [map_sub,hsamples,sub_self]
  have hz := (periodic_zero_grid_iff_finite r hr _ hp).mpr hs
  exact piecewiseAffine_eq_of_grid_eq r hr u v hu hv (fun x hx => sub_eq_zero.mp (hz x hx))

/-- The finite-witness theorem is a finite detection criterion: the full
continuous solution space is zero exactly when all refined solutions have
zero nodal vectors. The vector has (mq)^2 explicitly indexed entries. -/
theorem finite_witness_detection_criterion (interval : ConvexDomainIntervalLemma)
    (q m : ℕ) (hq : 0 < q) (hm : 3 ≤ m) (S : FaceSystem q) :
    (∀ u, S.Solution u → u=0) ↔
    (∀ v, S.Solution v → PiecewiseAffine (m*q) v → finiteGridRestriction (m*q) v=0) := by
  constructor
  · intro h v hv hPL
    rw [h v hv,map_zero]
  · intro h u hu
    funext x
    by_contra hx
    have hne : u x ≠ 0 := hx
    obtain ⟨v,hv,hPL,z,hz,hn⟩ := (finite_witness interval q m hq hm S).mp ⟨u,hu,x,hne⟩
    exact hn ((periodic_zero_grid_iff_finite (m*q) (Nat.mul_pos (by omega) hq) v hv.2.1).mpr (h v hv hPL) z hz)

end Equivariant
