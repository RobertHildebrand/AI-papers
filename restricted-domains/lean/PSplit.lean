import PChart
import PCap
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Param
open Grid Body
set_option maxHeartbeats 240000
variable {J N : Type} [Fintype J] [Fintype N]

theorem halves (j : J) (A : Finset (J → ℝ)) :
    ∃ X Y : Finset (J → ℝ), X ⊆ A ∧ Y ⊆ A ∧ vnum A ≤ X.card+Y.card ∧
      wins (chart j false) X ∧
      ∀ x ∈ Y, ∃ t ∈ intrinsicInterior ℝ (chart j false),
        ∀ y ∈ Y, x ≠ y → form t x < form t y := by
  obtain ⟨B,sub,ho,e⟩ := (vertex_max A).1
  let p := fun x => ∃ t ∈ intrinsicInterior ℝ (chart j false),
    ∀ y ∈ B, x ≠ y → form t y < form t x
  let X := B.filter p
  let Y := B.filter (fun x => ¬p x)
  refine ⟨X,Y,(filter_subset _ _).trans sub,(filter_subset _ _).trans sub,?_,?_,?_⟩
  · rw [← e]
    exact (card_filter_add_card_filter_not (s:=B) p).ge
  · intro x hx
    obtain ⟨t,ht,h⟩ := (mem_filter.mp hx).2
    exact ⟨t,ht,fun y hy => h _ (mem_filter.mp hy).1⟩
  · intro x hx
    obtain ⟨t,ht,h⟩ := two_sides j (ho (mem_filter.mp hx).1)
    exact ⟨t,ht,fun y hy => (h.resolve_left (fun v => (mem_filter.mp hx).2 ⟨t,ht,v⟩)) _
      (mem_filter.mp hy).1⟩

theorem reflect_half (j : J) (A : Finset (J → ℝ)) (b : J → ℝ) :
    vnum A ≤ cap (chart j false) A + cap (chart j false) (A.image (fun x => b-x)) := by
  obtain ⟨X,Y,sx,sy,ub,w,h⟩ := halves j A
  apply ub.trans
  refine Nat.add_le_add (cap_le sx w) ?_
  let f := fun x : J → ℝ => b-x
  have inj : Function.Injective f := by intro x y e; exact sub_right_inj.mp e
  rw [← card_image_of_injective Y inj]
  apply cap_le (Finset.image_mono f sy)
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,h'⟩ := h u hu
  refine ⟨t,ht,?_⟩
  intro y hy ne
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  unfold f
  rw [map_sub,map_sub]
  exact sub_lt_sub_left (h' _ hv (fun e => ne (congrArg f e))) _

theorem symmetric (j : J) (A : Finset (J → ℝ))
    (h : ∃ b, ∀ x ∈ A, b-x ∈ A) :
    vnum A ≤ 2 * cap (chart j false) A := by
  obtain ⟨b,hb⟩ := h
  rw [two_mul]
  apply (reflect_half j A b).trans
  refine Nat.add_le_add (le_refl _) (cap_mono _ ?_)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hb x hx


end Param
