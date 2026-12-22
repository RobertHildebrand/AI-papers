import Roof
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Grid
variable {J N : Type} [Fintype J] [Fintype N]
theorem free_critical {A : Finset (N → ℝ)} {c : J → N → ℤ} {t : J → ℝ} {x}
    (hx : x ∈ A) (h : ∀ y ∈ A, x ≠ y → evalObj c t y < evalObj c t x)
    (off : J) (ho : t off = 1) :
    {x} ∈ critical A c (chart off false) := by
  let R := region A c (chart off false) {x}
  let U := {s : J → ℝ | True ∧ ∀ y ∈ A, x ≠ y → evalObj c s y < evalObj c s x}
  have hc (y) : Continuous (fun s => evalObj c s y) := by
    simp_rw [param_form]
    exact LinearMap.continuous_of_finiteDimensional _
  have hu : U ∈ 𝓝 t := by
    change ∀ᶠ s in 𝓝 t, True ∧ ∀ y ∈ A, x ≠ y → evalObj c s y < evalObj c s x
    refine (Filter.Eventually.of_forall (fun _ => True.intro)).and ((eventually_all_finite A.finite_toSet).mpr ?_)
    · intro y hy
      by_cases hxy : x = y
      · subst y; simp
      exact ((hc y).continuousAt.eventually_lt (hc x).continuousAt (h y hy hxy)).mono
        fun s hs _ => hs
  have hs {s : J → ℝ} (he : s off = 1) (hu' : s ∈ U) : s ∈ R := by
    refine ⟨⟨he,by simp⟩,?_⟩
    rw [unique_opt hx hu'.2]
  have ht : t ∈ R := hs ho ⟨trivial,h⟩
  have sub : R ⊆ chart off false := fun _ h => h.1
  have plane : ∀ s ∈ affineSpan ℝ R, s off = 1 := by
    let P : AffineSubspace ℝ (J → ℝ) :=
      { carrier := {s | s off = 1}
        smul_vsub_vadd_mem := by
          intro a p q r h1 h2 h3
          change p off = 1 at h1
          change q off = 1 at h2
          change r off = 1 at h3
          change a * (p off - q off) + r off = 1
          rw [h1,h2,h3]; ring }
    have hle : affineSpan ℝ R ≤ P := affineSpan_le.mpr fun s h => h.1.1
    exact fun _ h => hle h
  refine ⟨(affineSpan_mono ℝ sub).antisymm ?_,t,?_,unique_opt hx h⟩
  · rw [affineSpan_le]
    intro s hD
    let g : ℝ → J → ℝ := fun e => e • (s-t) + t
    have hcont : Continuous g := (continuous_id.smul continuous_const).add continuous_const
    have hg : ∀ᶠ e in 𝓝[>] (0:ℝ), g e ∈ U :=
      (hcont.continuousAt.eventually (show ∀ᶠ v in 𝓝 (g 0), v ∈ U by simpa [g] using hu)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨e,he,he0⟩ := (hg.and eventually_mem_nhdsWithin).exists
    have he' : e ≠ 0 := ne_of_gt he0
    have hge : g e ∈ R := hs (by simp [g,hD.1,ho]) he
    have hmem := (affineSpan ℝ R).smul_vsub_vadd_mem e⁻¹
      (subset_affineSpan ℝ R hge) (subset_affineSpan ℝ R ht) (subset_affineSpan ℝ R ht)
    change e⁻¹ • (g e - t) + t ∈ affineSpan ℝ R at hmem
    simpa [g,inv_smul_smul₀ he'] using hmem
  · let p : affineSpan ℝ R := ⟨t,subset_affineSpan ℝ R ht⟩
    refine mem_intrinsicInterior.mpr ⟨p,mem_interior_iff_mem_nhds.mpr ?_,rfl⟩
    have hv : ∀ᶠ v : affineSpan ℝ R in 𝓝 p, v.val ∈ U :=
      continuous_subtype_val.continuousAt.eventually hu
    exact hv.mono fun v h => hs (plane _ v.property) h
theorem free_count {X : Type} [Fintype X] (u : X → N → ℝ) (hn : Nonempty X)
    (c : J → N → ℤ) (off : J) (G : Finset X)
    (sep : ∀ x ∈ G, ∃ t : J → ℝ, t off = 1 ∧
       ∀ y, x ≠ y → evalObj c t (u y) < evalObj c t (u x)) :
    G.card ≤ (critical (univ.image u) c (chart off false)).ncard := by
  let A := univ.image u
  let f : X → Set (N → ℝ) := fun x => {u x}
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn f _ _ (critical_finite (univ_nonempty.image _) c _)
  · intro x hx
    obtain ⟨t,ho,h⟩ := sep x hx
    apply free_critical (mem_image_of_mem u (mem_univ x)) _ off ho
    intro z hz hne
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    exact h y (fun e => hne (congrArg u e))
  · intro x hx y _ he
    obtain ⟨t,_,h⟩ := sep x hx
    have eq : u y = u x := show u y ∈ f x from he.symm ▸ (show u y ∈ f y from rfl)
    by_contra ne
    exact (h y ne).ne (congrArg (evalObj c t) eq)
end Grid
