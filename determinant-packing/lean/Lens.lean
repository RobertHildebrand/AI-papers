import Literature
import Tiles
open MeasureTheory Delta Set Matrix
open scoped Pointwise
noncomputable section
namespace Radial
variable {n m : ℕ} {A : Fin m → IV n} {b : IV m} {x : IV n} {L : Set (V n)}

def lens (L : Set (V n)) (c : V n) : Set (V n) := {d | c+d ∈ L ∧ c-d ∈ L}
theorem lens_compact (hL : IsCompact L) (c : V n) : IsCompact (lens L c) := by
  have eq : lens L c = ((fun x => x-c) '' L) ∩ ((fun x => c-x) ⁻¹' L) := by
    ext d
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨⟨c+d,h,by simp⟩,h'⟩
    · rintro ⟨⟨x,hx,rfl⟩,h⟩
      exact ⟨by simpa using hx,h⟩
  rw [eq]
  exact (hL.image (continuous_id.sub continuous_const)).inter_right
    (hL.isClosed.preimage (continuous_const.sub continuous_id))

theorem lens_convex (cv : Convex ℝ L) (c : V n) : Convex ℝ (lens L c) := by
  intro x hx y hy r s hr hs sum
  have a := cv hx.1 hy.1 hr hs sum
  have b := cv hx.2 hy.2 hr hs sum
  constructor
  · rwa [smul_add,smul_add,add_add_add_comm,← add_smul,sum,one_smul] at a
  · rwa [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,sum,one_smul] at b

theorem lens_volume (hL : IsCompact L) (c : V n) :
    overlap L c = volume.real (lens L c) := by
  let S := (fun y : V n => (2:ℝ) • c-y) ⁻¹' L
  have hS : MeasurableSet S := (measurable_const.sub measurable_id) hL.measurableSet
  have eq : (fun d => c+d) ⁻¹' (S ∩ L) = lens L c := by
    ext d
    change ((2:ℝ) • c - (c+d) ∈ L ∧ c+d ∈ L) ↔ (c+d ∈ L ∧ c-d ∈ L)
    rw [two_smul,add_sub_add_left_eq_sub]
    exact and_comm
  change (∫ x in L, S.indicator (fun _ => (1:ℝ)) x) = _
  rw [integral_indicator_const _ hS,smul_eq_mul,mul_one,Measure.real_def,
      Measure.restrict_apply hS,← measure_preimage_add volume c,eq,Measure.real_def]

theorem fit {c u : V n} {z : ℝ} (hx : irred A b x)
    (hu : ∀ i, realRows A i ⬝ᵥ u ≤ 1) (K : Set (V n)) (hc : clip K c = c ⬝ᵥ u)
    (G : Finset (IV n)) (hy : ∀ y ∈ G, feasible A b y ∧ z ≤ height A b K c y)
    (hz : z ≤ height A b K c x) :
    (⋃ y ∈ G, tile A b x (u-castV x) y) ⊆
      (3/2-clip K c+height A b K c x-z) • dualSet (lens (body A b x) c) := by
  let R := 3/2-clip K c+height A b K c x-z
  have pos : 0 < R := by
    unfold R
    linarith [show clip K c ≤ 1 from min_le_right _ _]
  intro w hw
  obtain ⟨y,hy'⟩ := mem_iUnion.mp hw
  obtain ⟨yg,h⟩ := mem_iUnion.mp hy'
  obtain ⟨v,hv,eq⟩ := tile_mem h
  refine ⟨R⁻¹ • w,?_,smul_inv_smul₀ pos.ne' w⟩
  intro d hd
  rw [dotProduct_smul,smul_eq_mul,abs_mul,abs_inv,abs_of_pos pos,
    inv_mul_le_iff₀ pos,mul_one,eq,show castV y + (u-castV x) = castV y-castV x+u by abel]
  obtain ⟨fy,ty⟩ := hy y yg
  have ry (i) : realRows A i ⬝ᵥ castV y ≤ b i := by
    rw [realRows,castdot]; exact_mod_cast fy i
  unfold R height
  unfold height at ty
  rw [hc] at ty ⊢
  exact shifted_center hx.1 _ _ _ _ _ _ _ ry hu hd.1 hd.2
    (fun l hl => (polar_test.mp hv l hl).le) ty
#print axioms lens_compact
#print axioms lens_convex
#print axioms lens_volume
#print axioms fit
end Radial
