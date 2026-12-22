import Fiber
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Grid
variable {N J : Type} [Fintype N] [Fintype J]

omit [Fintype J] in
theorem extend_flat {U : Set (J → ℝ)} {t} (ht : t ∈ intrinsicInterior ℝ U)
    (f : (J → ℝ) →ₗ[ℝ] ℝ) (hn : ∀ x ∈ U, 0 ≤ f x) (hz : f t = 0)
    {s} (hs : s ∈ U) : f s = 0 := by
  have ht' := intrinsicInterior_subset ht
  obtain ⟨p,hp,rfl⟩ := mem_intrinsicInterior.mp ht
  let g : ℝ → affineSpan ℝ U := fun e =>
    ⟨e • (p.val - s) + p.val,
      (affineSpan ℝ U).smul_vsub_vadd_mem e p.property
        (subset_affineSpan ℝ U hs) p.property⟩
  have ge : g 0 = p := by apply Subtype.ext; simp [g]
  have hg : Continuous g :=
    Continuous.subtype_mk (by fun_prop) _
  have hu : ∀ᶠ e in 𝓝[>] (0:ℝ), (g e).val ∈ U := by
    have h : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 p) := ge ▸
      (hg.continuousAt (x:=0)).continuousWithinAt
    exact h (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨e,he,he0⟩ := (hu.and eventually_mem_nhdsWithin).exists
  have hb := hn _ he
  change 0 ≤ f (e • (p.val-s)+p.val) at hb
  rw [map_add,map_smul,map_sub,hz,smul_eq_mul] at hb
  have eh : 0 < e := he0
  exact le_antisymm (by nlinarith) (hn s hs)

variable {A : Finset (N → ℝ)} {c : J → N → ℤ} {D : Set (J → ℝ)} {F : Set (N → ℝ)}
theorem mw_prop1 (hne : F.Nonempty) {t} (ht : t ∈ intrinsicInterior ℝ (region A c D F)) :
    region A c D (optimal A c t) = region A c D F := by
  obtain ⟨x,hx⟩ := hne
  have hm := (intrinsicInterior_subset ht).2
  apply Set.Subset.antisymm
  · exact fun s hs => ⟨hs.1,hm.trans hs.2⟩
  intro s hs
  refine ⟨hs.1,?_⟩
  intro y hy
  let f := form (fun i => form (vec (c i)) x) - form (fun i => form (vec (c i)) y)
  have e (s) : f s = evalObj c s x - evalObj c s y := by rw [param_form,param_form]; rfl
  have hh (u) (hu : u ∈ region A c D F) : 0 ≤ f u := by
    rw [e]; exact sub_nonneg.mpr ((hu.2 hx).2 y hy.1)
  have he : f t = 0 := by
    rw [e,sub_eq_zero]
    exact le_antisymm (hy.2 _ (hm hx).1) ((hm hx).2 _ hy.1)
  have eq := extend_flat ht f hh he hs
  rw [e,sub_eq_zero] at eq
  exact ⟨hy.1,fun z hz => ((hs.2 hx).2 z hz).trans_eq eq⟩

theorem ri_constant (hne : F.Nonempty) {t u} (ht : t ∈ intrinsicInterior ℝ (region A c D F))
    (hu : u ∈ intrinsicInterior ℝ (region A c D F)) :
    optimal A c t = optimal A c u := by
  have h := intrinsicInterior_subset hu
  have g := intrinsicInterior_subset ht
  rw [← mw_prop1 hne ht] at h
  rw [← mw_prop1 hne hu] at g
  exact Set.Subset.antisymm h.2 g.2
end Grid
