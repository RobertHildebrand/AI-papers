import Mathlib

namespace Equivariant

/-- An affine function nonnegative on a set and zero at a relative-interior
point vanishes on the whole set. Convexity is not required: the relative
ball already supplies the small extension past the zero point. -/
theorem affine_zero_of_intrinsicInterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (f : E →ᵃ[ℝ] ℝ) (p : E) (hp : p ∈ intrinsicInterior ℝ K)
    (hnonneg : ∀ x ∈ K, 0 ≤ f x) (hzero : f p=0) : ∀ y ∈ K, f y=0 := by
  intro y hy
  obtain ⟨p',hp',hpp⟩ := mem_intrinsicInterior.mp hp
  letI : Nonempty (affineSpan ℝ K) := ⟨p'⟩
  let A := affineSpan ℝ K
  let y' : A := ⟨y,subset_affineSpan ℝ K hy⟩
  let line : ℝ → A := fun t => AffineMap.lineMap y' p' (1+t)
  have hcont : Continuous line := AffineMap.lineMap_continuous.comp (continuous_const.add continuous_id)
  have hlim : Filter.Tendsto line (nhds 0) (nhds p') := by
    have he : line 0=p' := by simp [line]
    simpa only [he] using hcont.continuousAt.tendsto (x := (0:ℝ))
  have hmem : line ⁻¹' ((↑) ⁻¹' K) ∈ nhds (0:ℝ) :=
    hlim.eventually (mem_interior_iff_mem_nhds.mp hp')
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hz : (line (ε/2):E) ∈ K := by
    apply hball
    change dist (ε/2) (0:ℝ) < ε
    rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
    linarith
  have hformula (t : ℝ) : f (line t:E)=(1-(1+t))*f y+(1+t)*f p := by
    change (f.comp A.subtype) (AffineMap.lineMap y' p' (1+t))=_
    rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]
    change (1-(1+t))*f y+(1+t)*f (p':E)=_
    rw [hpp]
  have hfz := hnonneg _ hz
  rw [hformula,hzero] at hfz
  have hfy := hnonneg y hy
  nlinarith

end Equivariant
