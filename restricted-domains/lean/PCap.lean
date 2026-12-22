import Fiber
import BBounded
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Param
open Grid Body
set_option maxHeartbeats 1200000
variable {J N : Type} [Fintype J] [Fintype N]

def wins (D : Set (J → ℝ)) (B : Finset (J → ℝ)) :=
  ∀ x ∈ B, ∃ t ∈ intrinsicInterior ℝ D, ∀ y ∈ B, x ≠ y → form t y < form t x

def cap (D : Set (J → ℝ)) (A : Finset (J → ℝ)) :=
  ((A.powerset.filter (wins D))).sup Finset.card

variable {A B : Finset (J → ℝ)} {D : Set (J → ℝ)}
theorem cap_le (sub : B ⊆ A) (w : wins D B) : B.card ≤ cap D A :=
  le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr sub,w⟩)

theorem best (D : Set (J → ℝ)) (A : Finset (J → ℝ)) :
    ∃ B ⊆ A, wins D B ∧ B.card = cap D A := by
  let U := A.powerset.filter (wins D)
  have hn : U.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [wins]⟩⟩
  obtain ⟨B,hB,hi⟩ := exists_max_image U Finset.card hn
  obtain ⟨hs,hw⟩ := mem_filter.mp hB
  exact ⟨B,mem_powerset.mp hs,hw,(cap_le (mem_powerset.mp hs) hw).antisymm (Finset.sup_le hi)⟩

theorem cap_mono (D : Set (J → ℝ)) (sub : B ⊆ A) : cap D B ≤ cap D A := by
  obtain ⟨X,h,w,e⟩ := best D B
  exact e.ge.trans (cap_le (h.trans sub) w)

theorem cap_upper (D : Set (J → ℝ)) (A : Finset (J → ℝ)) : cap D A ≤ vnum A := by
  obtain ⟨B,h,w,e⟩ := best D A
  rw [← e]
  refine (vertex_max A).2 B h ?_
  intro x hx
  obtain ⟨t,_,ht⟩ := w x hx
  exact (outer_spec hx).mpr ⟨t,ht⟩

theorem cap_pos (hd : (intrinsicInterior ℝ D).Nonempty) (hn : A.Nonempty) : 0 < cap D A := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨t,ht⟩ := hd
  apply lt_of_lt_of_le (by simp : 0 < ({x} : Finset _).card)
  apply cap_le (singleton_subset_iff.mpr hx)
  intro y hy
  exact ⟨t,ht,by simp [mem_singleton.mp hy]⟩

theorem flip_grid (a : J → J → ℤ) (b : J → ℤ) (q : J → ℕ) :
    ∃ z, ∀ x ∈ (gridZ a b q).image vec, z - x ∈ (gridZ a b q).image vec := by
  let h := b+b+∑ i, ((q i:ℤ)-1) • a i
  refine ⟨vec h,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  let v : Pts q := fun i => ⟨q i - 1 - (u i).val,by have := (u i).isLt; omega⟩
  have eq : pointZ a b v + pointZ a b u = h := by
    unfold pointZ h
    rw [add_add_add_comm,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← add_smul]
    have hi : ((v i).val:ℤ) + (u i).val = (q i:ℤ)-1 := by
      have := (u i).isLt
      simp only [v]
      omega
    rw [hi]
  rw [← eq,vadd,add_sub_cancel_right]
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ v))
end Param
