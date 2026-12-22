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
theorem plane_in (j : J) {t : J → ℝ} (ht : t j = 1) :
    t ∈ intrinsicInterior ℝ (chart j false) := by
  let P : AffineSubspace ℝ (J → ℝ) :=
    { carrier := {s | s j = 1}
      smul_vsub_vadd_mem := by
        intro a p q r h1 h2 h3
        change p j = 1 at h1
        change q j = 1 at h2
        change r j = 1 at h3
        change a * (p j - q j) + r j = 1
        rw [h1,h2,h3]; ring }
  have hle : affineSpan ℝ (chart j false) ≤ P := affineSpan_le.mpr fun s h => h.1
  have mem : t ∈ chart j false := ⟨ht,by simp⟩
  refine mem_intrinsicInterior.mpr ⟨⟨t,subset_affineSpan ℝ _ mem⟩,
    mem_interior_iff_mem_nhds.mpr ?_,rfl⟩
  exact Eventually.of_forall fun v => ⟨hle v.property,by simp⟩

theorem swap_form (a x : J → ℝ) : form a x = form x a := by
  change (∑ i, a i * x i) = ∑ i, x i * a i
  simp_rw [mul_comm]

theorem perturb (j : J) {B : Finset (J → ℝ)} {x} (hx : x ∈ outer B) :
    ∃ a : J → ℝ, a j ≠ 0 ∧ ∀ y ∈ B, x ≠ y → form a y < form a x := by
  obtain ⟨a,ha⟩ := (outer_spec (mem_filter.mp hx).1).mp hx
  by_cases h : a j = 0
  · let g : ℝ → J → ℝ := fun r i => a i + r
    have hc (y : J → ℝ) : Continuous (fun r => form (g r) y) := by
      simp_rw [fun r => swap_form (g r) y]
      exact (form y).continuous_of_finiteDimensional.comp
        (continuous_pi fun i => continuous_const.add continuous_id)
    have gz : g 0 = a := by ext; simp [g]
    have ev : ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ B, x ≠ y → form (g r) y < form (g r) x := by
      apply (eventually_all_finite B.finite_toSet).mpr
      intro y hy
      by_cases ne : x = y
      · subst y; simp
      exact ((hc y).continuousAt.eventually_lt (hc x).continuousAt (by rw [gz];exact ha y hy ne)).mono
        fun _ hv _ => hv
    obtain ⟨r,hr,hr0⟩ := ((ev.filter_mono (nhdsWithin_le_nhds :
      𝓝[>] (0:ℝ) ≤ 𝓝 0)).and eventually_mem_nhdsWithin).exists
    exact ⟨g r,by simpa [g,h] using (ne_of_gt (show 0 < r from hr0)),hr⟩
  · exact ⟨a,h,ha⟩

theorem two_sides (j : J) {B : Finset (J → ℝ)} {x} (hx : x ∈ outer B) :
    ∃ t ∈ intrinsicInterior ℝ (chart j false),
      (∀ y ∈ B, x ≠ y → form t y < form t x) ∨
      (∀ y ∈ B, x ≠ y → form t x < form t y) := by
  obtain ⟨a,hn,h⟩ := perturb j hx
  let t := (a j)⁻¹ • a
  have eq (y : J → ℝ) : form t y = (a j)⁻¹ * form a y := by
    rw [swap_form t,swap_form a]
    exact map_smul (form y) _ _
  refine ⟨t,plane_in j (by simp [t,hn]),?_⟩
  rcases lt_or_gt_of_ne hn with hn'|hn'
  · right
    intro y hy ne
    rw [eq,eq]
    exact mul_lt_mul_of_neg_left (h y hy ne) (inv_lt_zero.mpr hn')
  · left
    intro y hy ne
    rw [eq,eq]
    exact mul_lt_mul_of_pos_left (h y hy ne) (inv_pos.mpr hn')
end Param
