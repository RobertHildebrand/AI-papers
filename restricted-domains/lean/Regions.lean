import Rectangles
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Grid
variable {J N : Type} [Fintype J] [Fintype N]
def vec (a : N → ℤ) : N → ℝ := fun i => a i
def evalObj (c : J → N → ℤ) (t : J → ℝ) : (N → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, t i • form (vec (c i))
def hull (A : Finset (N → ℝ)) := convexHull ℝ (A : Set (N → ℝ))
def optimal (A : Finset (N → ℝ)) (c : J → N → ℤ) (t : J → ℝ) :=
  {x ∈ hull A | ∀ y ∈ hull A, evalObj c t y ≤ evalObj c t x}
def region (A : Finset (N → ℝ)) (c : J → N → ℤ) (D : Set (J → ℝ)) (F : Set (N → ℝ)) :=
  {t ∈ D | F ⊆ optimal A c t}
def critical (A : Finset (N → ℝ)) (c : J → N → ℤ) (D : Set (J → ℝ)) :=
  {F : Set (N → ℝ) | affineSpan ℝ (region A c D F) = affineSpan ℝ D ∧
    ∃ t ∈ intrinsicInterior ℝ (region A c D F), optimal A c t = F}

omit [Fintype J] [Fintype N] in
theorem gen_mem {A : Finset (N → ℝ)} {x} (hx : x ∈ A) : x ∈ hull A :=
  subset_convexHull ℝ _ hx

theorem param_form (c : J → N → ℤ) (x : N → ℝ) (t : J → ℝ) :
    evalObj c t x = form (fun i => form (vec (c i)) x) t := by
  simp [evalObj,LinearMap.sum_apply]
  change (∑ i, t i * form (vec (c i)) x) = ∑ i, form (vec (c i)) x * t i
  simp [mul_comm]

theorem crit_tie {A : Finset (N → ℝ)} {c : J → N → ℤ} {D : Set (J → ℝ)}
    {F} (hf : F ∈ critical A c D) {x y} (hx : x ∈ F) (hy : y ∈ F)
    {t} (ht : t ∈ D) : evalObj c t x = evalObj c t y := by
  let f := form (fun i => form (vec (c i)) x) - form (fun i => form (vec (c i)) y)
  have e (s) : f s = evalObj c s x - evalObj c s y := by rw [param_form,param_form]; rfl
  have sub : affineSpan ℝ (region A c D F) ≤ (LinearMap.ker f).toAffineSubspace := by
    rw [affineSpan_le]
    intro s hs
    have a := hs.2 hx
    have b := hs.2 hy
    change f s = 0
    rw [e,sub_eq_zero]
    exact le_antisymm (b.2 x a.1) (a.2 y b.1)
  rw [hf.1] at sub
  exact sub_eq_zero.mp ((e t).symm.trans (show f t = 0 from sub (subset_affineSpan ℝ D ht)))

theorem unique_opt {A : Finset (N → ℝ)} {c : J → N → ℤ} {t : J → ℝ} {x}
    (hx : x ∈ A) (h : ∀ y ∈ A, x ≠ y → evalObj c t y < evalObj c t x) :
    optimal A c t = {x} := by
  let f := evalObj c t
  have le (y) (hy : y ∈ A) : f y ≤ f x := by
    by_cases e : x = y
    · rw [e]
    exact (h _ hy e).le
  obtain ⟨hl,he⟩ := opt_hull (A : Set _) f _ le
  have hi : {y ∈ (A : Set _) | f y = f x} = {x} := by
    ext y
    exact ⟨fun he => by by_contra hn; exact (h y he.1 (Ne.symm hn)).ne he.2,
      fun e => by change y = x at e; subst y; exact ⟨hx,rfl⟩⟩
  rw [hi,convexHull_singleton] at he
  ext y
  constructor
  · intro hy
    rw [← he]
    exact ⟨hy.1,(hl _ hy.1).antisymm (hy.2 x (gen_mem hx))⟩
  · intro e; change y = x at e; subst y; exact ⟨gen_mem hx,hl⟩

/-- A normalized chart either allows all slopes or requires nonnegative slopes. -/
def chart (off : J) (pos : Bool) :=
  {t : J → ℝ | t off = 1 ∧ (pos = true → ∀ i, 0 ≤ t i)}

theorem unique_critical {A : Finset (N → ℝ)} {c : J → N → ℤ} {t : J → ℝ} {x}
    (hx : x ∈ A) (h : ∀ y ∈ A, x ≠ y → evalObj c t y < evalObj c t x)
    (off : J) (pos : Bool) (ho : t off = 1) (hp : ∀ i, 0 < t i) :
    {x} ∈ critical A c (chart off pos) := by
  let R := region A c (chart off pos) {x}
  let U := {s : J → ℝ | (∀ i, 0 < s i) ∧ ∀ y ∈ A, x ≠ y → evalObj c s y < evalObj c s x}
  have hc (y) : Continuous (fun s => evalObj c s y) := by
    simp_rw [param_form]
    exact LinearMap.continuous_of_finiteDimensional _
  have hu : U ∈ 𝓝 t := by
    change ∀ᶠ s in 𝓝 t, (∀ i, 0 < s i) ∧ ∀ y ∈ A, x ≠ y → evalObj c s y < evalObj c s x
    refine (eventually_all.mpr ?_).and ((eventually_all_finite A.finite_toSet).mpr ?_)
    · intro i
      exact (continuous_apply i).continuousAt.eventually (eventually_gt_nhds (hp i))
    · intro y hy
      by_cases hxy : x = y
      · subst y; simp
      exact ((hc y).continuousAt.eventually_lt (hc x).continuousAt (h y hy hxy)).mono
        fun s hs _ => hs
  have hs {s : J → ℝ} (he : s off = 1) (hu' : s ∈ U) : s ∈ R := by
    refine ⟨⟨he,fun _ i => (hu'.1 i).le⟩,?_⟩
    rw [unique_opt hx hu'.2]
  have ht : t ∈ R := hs ho ⟨hp,h⟩
  have sub : R ⊆ chart off pos := fun _ h => h.1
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
end Grid
