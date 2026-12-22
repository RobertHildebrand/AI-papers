import Fiber
import BBounded
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Param
open Grid Body
set_option maxHeartbeats 1200000
variable {J N : Type} [Fintype J] [Fintype N]

omit [Fintype J] in
theorem inside {R D : Set (J → ℝ)} (sub : R ⊆ D)
    (e : affineSpan ℝ R = affineSpan ℝ D) {t} (h : t ∈ intrinsicInterior ℝ R) :
    t ∈ intrinsicInterior ℝ D := by
  obtain ⟨p,hp,rfl⟩ := mem_intrinsicInterior.mp h
  apply mem_intrinsicInterior.mpr
  rw [← e]
  exact ⟨p,interior_mono (Set.preimage_mono sub) hp,rfl⟩

omit [Fintype J] in
theorem local_region {D R : Set (J → ℝ)} (sub : R ⊆ D)
    {t} (ht : t ∈ intrinsicInterior ℝ D)
    (hu : ∀ᶠ s in 𝓝 t, s ∈ D → s ∈ R) :
    affineSpan ℝ R = affineSpan ℝ D ∧ t ∈ intrinsicInterior ℝ R := by
  obtain ⟨p,hp,rfl⟩ := mem_intrinsicInterior.mp ht
  have hv : ∀ᶠ v : affineSpan ℝ D in 𝓝 p, v.val ∈ R :=
    ((continuous_subtype_val.continuousAt.eventually hu).and
      (mem_interior_iff_mem_nhds.mp hp)).mono fun _ h => h.1 h.2
  have ht : p.val ∈ R := hv.self_of_nhds
  have e : affineSpan ℝ R = affineSpan ℝ D := by
    refine (affineSpan_mono ℝ sub).antisymm ?_
    rw [affineSpan_le]
    intro s hd
    let g : ℝ → J → ℝ := fun a => a • (s-p.val) + p.val
    have hg : Continuous g := (continuous_id.smul continuous_const).add continuous_const
    let u : ℝ → affineSpan ℝ D := fun a => ⟨g a,(affineSpan ℝ D).smul_vsub_vadd_mem a
      (subset_affineSpan ℝ D hd) p.property p.property⟩
    have hc : Continuous u := hg.subtype_mk _
    have hz : u 0 = p := Subtype.ext (by simp [u,g])
    have ev : ∀ᶠ a in 𝓝[>] (0:ℝ), g a ∈ R :=
      (hc.continuousAt.eventually (show ∀ᶠ v : affineSpan ℝ D in 𝓝 (u 0), v.val ∈ R by
        rw [hz]; exact hv)).filter_mono nhdsWithin_le_nhds
    obtain ⟨a,ha,ha0⟩ := (ev.and eventually_mem_nhdsWithin).exists
    have hn : a ≠ 0 := ne_of_gt ha0
    have hmem := (affineSpan ℝ R).smul_vsub_vadd_mem a⁻¹
      (subset_affineSpan ℝ R ha) (subset_affineSpan ℝ R ht) (subset_affineSpan ℝ R ht)
    change a⁻¹ • (g a - p.val) + p.val ∈ affineSpan ℝ R at hmem
    simpa [g,inv_smul_smul₀ hn] using hmem
  refine ⟨e,mem_intrinsicInterior.mpr ?_⟩
  rw [e]
  exact ⟨p,mem_interior_iff_mem_nhds.mpr hv,rfl⟩

theorem strict_region {A : Finset (N → ℝ)} {c : J → N → ℤ} {D : Set (J → ℝ)} {t x}
    (ht : t ∈ intrinsicInterior ℝ D) (hx : x ∈ A)
    (h : ∀ y ∈ A, x ≠ y → evalObj c t y < evalObj c t x) :
    {x} ∈ critical A c D := by
  have hc (y) : Continuous (fun s => evalObj c s y) := by
    simp_rw [param_form]
    exact LinearMap.continuous_of_finiteDimensional _
  have hu : ∀ᶠ s in 𝓝 t, ∀ y ∈ A, x ≠ y → evalObj c s y < evalObj c s x := by
    apply (eventually_all_finite A.finite_toSet).mpr
    intro y hy
    by_cases hxy : x = y
    · subst y; simp
    exact ((hc y).continuousAt.eventually_lt (hc x).continuousAt (h y hy hxy)).mono
      fun s hs _ => hs
  have hr := local_region (R:=region A c D {x}) (fun _ h => h.1) ht
    (hu.mono fun _ hs hd => ⟨hd,by rw [unique_opt hx hs]⟩)
  exact ⟨hr.1,t,hr.2,unique_opt hx h⟩
end Param
