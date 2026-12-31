import Equivariant.Transport

namespace Equivariant

/-- Two signed maps from the same triangle onto the same target have equal
sign and displacement. The first map only needs to map into the target;
the second needs to cover it. This eliminates independent cycle conditions. -/
theorem signed_transport_unique (L : Point ≃ₗ[ℝ] Point) (v : Point)
    (B : Set Point) (s t : ℝ) (d e : Point)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hinto : ∀ x ∈ (fun y => v + L y) '' standardTriangle, s • x+d ∈ B)
    (honto : ∀ z ∈ B, ∃ y ∈ (fun y => v + L y) '' standardTriangle, t • y+e=z) :
    s=t ∧ d=e := by
  have htt : t*t=1 := by rcases ht with rfl | rfl <;> norm_num
  have hts : t*s=1 ∨ t*s= -1 := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
  have hself : ∀ x ∈ (fun y => v + L y) '' standardTriangle,
      (t*s) • x + t • (d-e) ∈ (fun y => v + L y) '' standardTriangle := by
    intro x hx
    obtain ⟨y,hy,he⟩ := honto _ (hinto x hx)
    have hyEq : y=(t*s) • x + t • (d-e) := by
      calc
        y = t • (t • y) := by rw [← mul_smul, htt, one_smul]
        _ = t • (s • x+d-e) := by rw [← he]; congr 1 <;> module
        _ = (t*s) • x + t • (d-e) := by module
    rwa [← hyEq]
  obtain ⟨hprod,hshift⟩ := affine_triangle_signed_selfmap L v (t*s) (t • (d-e)) hts hself
  have heq : s=t := by rcases ht with rfl | rfl <;> nlinarith
  refine ⟨heq,?_⟩
  have ht0 : t ≠ 0 := by nlinarith
  exact sub_eq_zero.mp ((smul_eq_zero.mp hshift).resolve_left ht0)

/-- Given one root parametrization for each triangle, every map between
triangles automatically agrees with those parametrizations. This is the
geometric step used to justify non-tree edges in reconstruction. -/
theorem root_transport_compatibility (L : Point ≃ₗ[ℝ] Point) (v : Point)
    (I J : Set Point) (si sj se : ℝ) (di dj de : Point)
    (hi : si=1 ∨ si= -1) (hj : sj=1 ∨ sj= -1) (he : se=1 ∨ se= -1)
    (hri : ∀ x ∈ (fun y => v + L y) '' standardTriangle, si • x+di ∈ I)
    (hrj : ∀ z ∈ J, ∃ x ∈ (fun y => v + L y) '' standardTriangle, sj • x+dj=z)
    (hij : ∀ y ∈ I, se • y+de ∈ J) :
    se*si=sj ∧ se • di+de=dj := by
  have hsign : se*si=1 ∨ se*si= -1 := by
    rcases he with rfl | rfl <;> rcases hi with rfl | rfl <;> norm_num
  apply signed_transport_unique L v J (se*si) sj (se • di+de) dj hsign hj
  · intro x hx
    have h := hij _ (hri x hx)
    convert h using 1
    module
  · exact hrj

/-- The root-copy formula therefore satisfies every triangle identification,
including those not used to choose the root parametrizations. -/
theorem root_copies_satisfy_edge (L : Point ≃ₗ[ℝ] Point) (v : Point)
    (I J : Set Point) (si sj se : ℝ) (di dj de : Point)
    (hi : si=1 ∨ si= -1) (hj : sj=1 ∨ sj= -1) (he : se=1 ∨ se= -1)
    (hri : ∀ x ∈ (fun y => v + L y) '' standardTriangle, si • x+di ∈ I)
    (hriOnto : ∀ y ∈ I, ∃ x ∈ (fun z => v + L z) '' standardTriangle, si • x+di=y)
    (hrj : ∀ z ∈ J, ∃ x ∈ (fun y => v + L y) '' standardTriangle, sj • x+dj=z)
    (hij : ∀ y ∈ I, se • y+de ∈ J)
    (root fi fj : Point → ℝ)
    (hfi : ∀ x ∈ (fun y => v + L y) '' standardTriangle, fi (si • x+di)=si*root x)
    (hfj : ∀ x ∈ (fun y => v + L y) '' standardTriangle, fj (sj • x+dj)=sj*root x) :
    ∀ y ∈ I, fj (se • y+de)=se*fi y := by
  obtain ⟨hs,hd⟩ := root_transport_compatibility L v I J si sj se di dj de hi hj he hri hrj hij
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hriOnto y hy
  have hpoint : se • (si • x+di)+de=sj • x+dj := by
    rw [smul_add, ← mul_smul, hs, add_assoc, hd]
  rw [hpoint, hfi x hx, hfj x hx, ← hs]
  ring

end Equivariant
