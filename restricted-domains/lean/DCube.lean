import PFinish
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

open Filter Topology
variable {J : Type} [Fintype J]
def cube (j : J) := {t : J → ℝ | t j = 1 ∧ ∀ i, 0 ≤ t i ∧ t i ≤ 1}

theorem cube_in (j : J) (t : J → ℝ) (eq : t j = 1)
    (h : ∀ i, i ≠ j → 0 < t i ∧ t i < 1) : t ∈ intrinsicInterior ℝ (cube j) := by
  have sub : cube j ⊆ chart j false := fun _ hv => ⟨hv.1,by simp⟩
  have e : ∀ᶠ s in 𝓝 t, ∀ i, i ≠ j → 0 < s i ∧ s i < 1 := by
    apply eventually_all.mpr
    intro i
    by_cases he : i = j
    · subst i; simp
    exact ((continuous_apply i).continuousAt.eventually
      (Ioo_mem_nhds (h i he).1 (h i he).2)).mono fun _ hv _ => hv
  apply (local_region sub (plane_in j eq) ?_).2
  filter_upwards [e] with s hs hd
  refine ⟨hd.1,fun i => ?_⟩
  by_cases he : i = j
  · simp [he,hd.1]
  exact ⟨(hs i he).1.le,(hs i he).2.le⟩

theorem normal (j : J) (a : J → ℝ) (pos : ∀ i, 0 < a i)
    (big : ∀ i, i ≠ j → a i < a j) :
    ∃ t ∈ intrinsicInterior ℝ (cube j), ∀ y x, form a y < form a x → form t y < form t x := by
  let t := (a j)⁻¹ • a
  have hj := pos j
  have h (i) : t i = a i / a j := by simp [t,div_eq_mul_inv,mul_comm]
  refine ⟨t,cube_in j _ (by rw [h,div_self hj.ne']) (fun i hi => ?_),?_⟩
  · rw [h]; exact ⟨div_pos (pos i) hj,(div_lt_one hj).mpr (big _ hi)⟩
  intro y x he
  rw [swap_form t y,swap_form t x]
  unfold t
  rw [map_smul,map_smul,swap_form y,swap_form x]
  exact mul_lt_mul_of_pos_left he (inv_pos.mpr hj)

theorem cube_pos (j : J) (q : J → ℕ) (hq : ∀ i, 0 < q i) : 1 ≤ cap (cube j) (rect q) := by
  have h : (intrinsicInterior ℝ (cube j)).Nonempty := by
    classical
    refine ⟨_,cube_in j (fun i => if i = j then 1 else 1/2) (by simp) ?_⟩
    intro i hi; norm_num [hi]
  exact cap_pos h ⟨_,(mem_rect q).mpr ⟨fun _ => 0,hq,rfl⟩⟩

theorem score_count {X : Type} (G : Finset X) (f : X → J → ℝ) (q : J → ℕ) (j : J)
    (sub : ∀ x ∈ G, f x ∈ rect q)
    (sep : ∀ x ∈ G, ∃ a : J → ℝ, (∀ i, 0 < a i) ∧ (∀ i, i ≠ j → a i < a j) ∧
      ∀ y ∈ G, x ≠ y → form a (f y) < form a (f x)) :
    G.card ≤ cap (cube j) (rect q) := by
  have inj : Set.InjOn f (G : Set X) := by
    intro x hx y hy e
    obtain ⟨a,_,_,ha⟩ := sep x hx
    by_contra ne
    exact (ha y hy ne).ne (congrArg (form a) e.symm)
  rw [← card_image_of_injOn inj]
  apply cap_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact sub x hx
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨a,hp,hb,ha⟩ := sep x hx
  obtain ⟨t,ht,he⟩ := normal j a hp hb
  refine ⟨t,ht,?_⟩
  intro u hu ne
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  exact he _ _ (ha y hy (fun e => ne (congrArg f e)))
end Sector
