import DStack
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J]

def rays (D : Set (J → ℝ)) := {x | ∃ t ∈ intrinsicInterior ℝ D, ∃ a : ℝ, 0 < a ∧ x = a • t}

theorem closure_wins (D : Set (J → ℝ)) (B : Finset (J → ℝ)) :
    wins D B ↔ ∀ x ∈ B, ∃ t ∈ closure (rays D), ∀ y ∈ B, x ≠ y → form t y < form t x := by
  constructor
  · intro h x hx
    obtain ⟨t,ht,hh⟩ := h x hx
    exact ⟨t,subset_closure ⟨t,ht,1,one_pos,(one_smul ℝ t).symm⟩,hh⟩
  intro h x hx
  obtain ⟨t,ht,lt⟩ := h x hx
  have hc (y : J → ℝ) : Continuous (fun s => form s y) := by
    simp_rw [fun s => swap_form s y]
    exact (form y).continuous_of_finiteDimensional
  have hu : ∀ᶠ s in 𝓝 t, ∀ y ∈ B, x ≠ y → form s y < form s x := by
    apply (eventually_all_finite B.finite_toSet).mpr
    intro y hy
    by_cases ne : x = y
    · subst y;simp
    exact ((hc y).continuousAt.eventually_lt (hc x).continuousAt (lt y hy ne)).mono fun _ hv _ => hv
  obtain ⟨_,hp,u,hu',a,ha,rfl⟩ := mem_closure_iff_nhds.mp ht _ hu
  refine ⟨u,hu',?_⟩
  intro y hy ne
  have he := hp y hy ne
  rw [swap_form _ y,swap_form _ x,map_smul,map_smul,swap_form y,swap_form x] at he
  exact lt_of_mul_lt_mul_left he ha.le

omit [Fintype J] in
theorem ray_order (j : J) (t : Option J → ℝ)
    (hp : 0 < t (some j)) (hu : t (some j) ≤ t none)
    (h : ∀ i, 0 ≤ t (some i) ∧ t (some i) ≤ t (some j)) :
    (t (some j))⁻¹ • t ∈ flank j := by
  constructor
  · change 1 ≤ (t (some j))⁻¹ * t none
    rw [inv_mul_eq_div]
    exact (one_le_div hp).mpr hu
  constructor
  · exact inv_mul_cancel₀ hp.ne'
  intro i
  change 0 ≤ (t (some j))⁻¹ * t (some i) ∧ (t (some j))⁻¹ * t (some i) ≤ 1
  rw [inv_mul_eq_div]
  exact ⟨div_nonneg (h i).1 hp.le,(div_le_one hp).mpr (h i).2⟩

def ordered (j : J) := {t : Option J → ℝ | t none = 1 ∧ t (some j) ≤ 1 ∧
  ∀ i, 0 ≤ t (some i) ∧ t (some i) ≤ t (some j)}

omit [Fintype J] in
theorem order_ray (j : J) (t : Option J → ℝ) (h : t ∈ flank j) :
    (t none)⁻¹ • t ∈ ordered j := by
  have hp : 0 < t none := lt_of_lt_of_le zero_lt_one h.1
  have e : t (some j) = 1 := h.2.1
  refine ⟨inv_mul_cancel₀ hp.ne',?_,?_⟩
  · change (t none)⁻¹ * t (some j) ≤ 1
    rw [inv_mul_eq_div,e]
    exact (div_le_one hp).mpr h.1
  intro i
  exact ⟨mul_nonneg (inv_nonneg.mpr hp.le) (h.2.2 i).1,
    mul_le_mul_of_nonneg_left ((h.2.2 i).2.trans e.ge) (inv_nonneg.mpr hp.le)⟩
end Sector
