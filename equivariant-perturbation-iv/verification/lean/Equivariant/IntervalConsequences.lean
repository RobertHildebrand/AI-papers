import Equivariant.Literature

namespace Equivariant

lemma linear_zero_on_span {k : ℕ} (g : Space k →ₗ[ℝ] ℝ) (d : Space k)
    (hd : g d=0) {v : Space k} (hv : v ∈ Submodule.span ℝ ({d} : Set (Space k))) :
    g v=0 := by
  have h : Submodule.span ℝ ({d} : Set (Space k)) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact hd
  exact h hv

/-- A common affine slope is zero when one profile vanishes at two points
whose difference is the fiber direction. -/
lemma affineWith_zero_direction {k : ℕ} (a : Space k → ℝ) (S : Set (Space k))
    (g : Space k →ₗ[ℝ] ℝ) (p d : Space k)
    (ha : AffineWith a S g) (hp : p ∈ S) (hpd : p+d ∈ S)
    (hz : a p=0) (hzd : a (p+d)=0) : g d=0 := by
  obtain ⟨c,hc⟩ := ha
  have h1 := hc p hp
  have h2 := hc (p+d) hpd
  rw [map_add] at h2
  linarith

/-- Affine behavior with zero directional slope is constancy along the
whole slice, including boundary points. -/
lemma affineWith_constant_slice {k : ℕ} (a : Space k → ℝ)
    (S : Set (Space k)) (p d : Space k) (g : Space k →ₗ[ℝ] ℝ)
    (ha : AffineWith a {x ∈ S | x-p ∈ Submodule.span ℝ ({d} : Set (Space k))} g)
    (hd : g d=0) :
    ∀ x ∈ S, ∀ y ∈ S,
      x-p ∈ Submodule.span ℝ ({d} : Set (Space k)) →
      y-p ∈ Submodule.span ℝ ({d} : Set (Space k)) → a x=a y := by
  obtain ⟨c,hc⟩ := ha
  intro x hx y hy hxp hyp
  have hxy : x-y ∈ Submodule.span ℝ ({d} : Set (Space k)) := by
    have h := (Submodule.span ℝ ({d} : Set (Space k))).sub_mem hxp hyp
    simpa only [sub_sub_sub_cancel_right] using h
  have hgxy := linear_zero_on_span g d hd hxy
  rw [map_sub] at hgxy
  rw [hc x ⟨hx,hxp⟩,hc y ⟨hy,hyp⟩]
  linarith

/-- The analytical part of the edge--triangle--triangle reduction.
All convex-domain and relative-interior conditions required by the
published interval lemma are explicit. Once the first slice contains two
zero endpoints, both other profiles are constant on their parallel slices.
No zero-slope hypothesis is assumed: it is derived from the endpoint data. -/
theorem interval_zero_edge_slices (interval : ConvexDomainIntervalLemma)
    (k : ℕ) (a b c : Space k → ℝ) (Ω : Set (Space k × Space k))
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hconv : Convex ℝ Ω)
    (hadd : ∀ p ∈ Ω, a p.1+b p.2=c (p.1+p.2))
    (d : Space k)
    (hflat : ∀ p ∈ Ω, ∀ v ∈ Submodule.span ℝ ({d} : Set (Space k)),
      ∀ w ∈ Submodule.span ℝ ({d} : Set (Space k)),
        (p.1+v,p.2+w) ∈ affineSpan ℝ Ω)
    (p₀ : Space k × Space k) (hp₀ : p₀ ∈ intrinsicInterior ℝ Ω)
    (p : Space k) (hp : p ∈ firstProjection Ω) (hpd : p+d ∈ firstProjection Ω)
    (hps : p-p₀.1 ∈ Submodule.span ℝ ({d} : Set (Space k)))
    (hz : a p=0) (hzd : a (p+d)=0) :
    (∀ x ∈ secondProjection Ω, ∀ y ∈ secondProjection Ω,
      x-p₀.2 ∈ Submodule.span ℝ ({d} : Set (Space k)) →
      y-p₀.2 ∈ Submodule.span ℝ ({d} : Set (Space k)) → b x=b y) ∧
    (∀ x ∈ sumProjection Ω, ∀ y ∈ sumProjection Ω,
      x-(p₀.1+p₀.2) ∈ Submodule.span ℝ ({d} : Set (Space k)) →
      y-(p₀.1+p₀.2) ∈ Submodule.span ℝ ({d} : Set (Space k)) → c x=c y) := by
  obtain ⟨g,hga,hgb,hgc⟩ := interval k a b c Ω ha hb hc hconv hadd
    (Submodule.span ℝ ({d} : Set (Space k))) hflat p₀ hp₀
  have hdmem : d ∈ Submodule.span ℝ ({d} : Set (Space k)) :=
    Submodule.subset_span (Set.mem_singleton d)
  have hpds : p+d-p₀.1 ∈ Submodule.span ℝ ({d} : Set (Space k)) := by
    have h := (Submodule.span ℝ ({d} : Set (Space k))).add_mem hps hdmem
    convert h using 1 <;> module
  have hgd : g d=0 := affineWith_zero_direction a _ g p d hga ⟨hp,hps⟩ ⟨hpd,hpds⟩ hz hzd
  exact ⟨affineWith_constant_slice b _ p₀.2 d g hgb hgd,
    affineWith_constant_slice c _ (p₀.1+p₀.2) d g hgc hgd⟩


/-- The full-dimensional conclusion is a consequence of the same single
literature hypothesis, by taking the direction subspace to be the whole space. -/
theorem interval_full_dimensional (interval : ConvexDomainIntervalLemma)
    (k : ℕ) (a b c : Space k → ℝ) (Ω : Set (Space k × Space k))
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hconv : Convex ℝ Ω)
    (hadd : ∀ p ∈ Ω, a p.1+b p.2=c (p.1+p.2))
    (hinterior : (interior Ω).Nonempty) :
    ∃ g : Space k →ₗ[ℝ] ℝ,
      AffineWith a (firstProjection Ω) g ∧
      AffineWith b (secondProjection Ω) g ∧
      AffineWith c (sumProjection Ω) g := by
  have hspan : affineSpan ℝ Ω=⊤ := affineSpan_eq_top_of_nonempty_interior
    (hinterior.mono (interior_mono (subset_convexHull ℝ Ω)))
  obtain ⟨p,hp⟩ := hinterior
  have hflat : ∀ p ∈ Ω, ∀ v ∈ (⊤ : Submodule ℝ (Space k)),
      ∀ w ∈ (⊤ : Submodule ℝ (Space k)), (p.1+v,p.2+w) ∈ affineSpan ℝ Ω := by
    intro p _ v _ w _
    rw [hspan]
    trivial
  obtain ⟨g,hga,hgb,hgc⟩ := interval k a b c Ω ha hb hc hconv hadd ⊤ hflat p
    (interior_subset_intrinsicInterior hp)
  exact ⟨g,by simpa [AffineWith] using hga,
    by simpa [AffineWith] using hgb,by simpa [AffineWith] using hgc⟩

end Equivariant
