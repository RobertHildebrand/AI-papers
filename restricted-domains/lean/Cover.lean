import Constancy
import Wall
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Grid
variable {N J : Type} [Fintype N] [Fintype J]
variable {A : Finset (N → ℝ)} {c : J → N → ℤ} {D : Set (J → ℝ)}
set_option maxHeartbeats 2000000

theorem stable_max (hc : Convex ℝ D) {t : J → ℝ} (ht : t ∈ D)
    {x} (hx : x ∈ A) (top : ∀ y ∈ A, evalObj c t y ≤ evalObj c t x)
    (ties : ∀ y ∈ A, evalObj c t y = evalObj c t x →
      ∀ s ∈ D, evalObj c s y = evalObj c s x) :
    ∃ F ∈ critical A c D, region A c D F = region A c D {x} := by
  let R := region A c D {x}
  have hmem (u) : u ∈ R ↔ u ∈ D ∧ ∀ y ∈ A, evalObj c u y ≤ evalObj c u x := by
    constructor
    · exact fun hu => ⟨hu.1,fun _ hy => (hu.2 (Set.mem_singleton x)).2 _ (gen_mem hy)⟩
    · exact fun h => ⟨h.1,Set.singleton_subset_iff.mpr
        ⟨gen_mem hx,(opt_hull _ _ _ h.2).1⟩⟩
  have hR := (hmem t).mpr ⟨ht,top⟩
  have cv : Convex ℝ R := by
    intro u hu v hv a b ha hb e
    refine (hmem _).mpr ⟨hc hu.1 hv.1 ha hb e,fun y hy => ?_⟩
    have h1 := ((hmem _).mp hu).2 y hy
    have h2 := ((hmem _).mp hv).2 y hy
    simp_rw [param_form] at h1 h2 ⊢
    simp only [map_add,map_smul,smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have span : affineSpan ℝ R = affineSpan ℝ D := by
    refine (affineSpan_mono ℝ (show R ⊆ D from fun _ h => h.1)).antisymm (affineSpan_le.mpr ?_)
    intro s hs
    let g : ℝ → J → ℝ := fun e => t + e • (s-t)
    have hd : ∀ᶠ e in 𝓝[>] (0:ℝ), g e ∈ D := by
      have h := (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
        (nhdsWithin_le_nhds (s:=Set.Ioi 0))
      exact (h.and eventually_mem_nhdsWithin).mono fun e he =>
        hc.add_smul_sub_mem ht hs ⟨le_of_lt he.2,he.1.le⟩
    have he : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ y ∈ A, evalObj c (g e) y ≤ evalObj c (g e) x := by
      apply (eventually_all_finite A.finite_toSet).mpr
      intro y hy
      rcases (top y hy).eq_or_lt with h|h
      · exact hd.mono fun e hg => (ties y hy h _ hg).le
      have ct (z) : Continuous (fun e => evalObj c (g e) z) := by
        simp_rw [param_form]
        exact (form _).toContinuousLinearMap.continuous.comp (by unfold g;fun_prop)
      have hh : evalObj c (g 0) y < evalObj c (g 0) x := by simpa [g] using h
      exact (((ct y).continuousAt.eventually_lt (ct x).continuousAt hh).filter_mono
        nhdsWithin_le_nhds).mono fun _ h' => h'.le
    obtain ⟨e,⟨h1,h2⟩,h3⟩ := ((hd.and he).and eventually_mem_nhdsWithin).exists
    have hp : e ≠ 0 := ne_of_gt h3
    have hm := (affineSpan ℝ R).smul_vsub_vadd_mem e⁻¹
      (subset_affineSpan ℝ R ((hmem _).mpr ⟨h1,h2⟩))
      (subset_affineSpan ℝ R hR) (subset_affineSpan ℝ R hR)
    change e⁻¹ • (g e-t) + t ∈ affineSpan ℝ R at hm
    simpa [g,add_sub_cancel_left,inv_smul_smul₀ hp] using hm
  obtain ⟨u,hu⟩ := (intrinsicInterior_nonempty cv).mpr ⟨t,hR⟩
  have eq := mw_prop1 (Set.singleton_nonempty x) hu
  exact ⟨optimal A c u,⟨by rw [eq]; exact span,u,by rw [eq];exact hu,rfl⟩,eq⟩
end Grid
