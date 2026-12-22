import BCount
import BTransfer
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem sub_outer {A B : Finset (J → ℝ)} (h : A ⊆ outer A) (sub : B ⊆ A) :
    B ⊆ outer B := by
  intro x hx
  obtain ⟨a,ha⟩ := (outer_spec (sub hx)).mp (h (sub hx))
  exact (outer_spec hx).mpr ⟨a,fun y hy => ha y (sub hy)⟩

omit [DecidableEq J] in
theorem positive_v {A : Finset (J → ℝ)} (h : A.Nonempty) : 0 < vnum A := by
  obtain ⟨x,hx⟩ := h
  apply lt_of_lt_of_le (show 0 < ({x} : Finset (J → ℝ)).card by simp)
  refine (vertex_max _).2 _ (singleton_subset_iff.mpr hx) ?_
  intro y hy
  exact (outer_spec hy).mpr ⟨0,fun z hz ne =>
    False.elim (ne ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm))⟩

omit [DecidableEq J] in
theorem partition_bound (S : Finset (J → ℤ)) (hn : S.Nonempty) (hd : 0 < Fintype.card J) :
    ∃ A ⊆ S, (∃ x ∈ A, ∀ y ∈ A, red (mesh J) y = red (mesh J) x) ∧
      vnum (S.image vec) ≤ (mesh J)^Fintype.card J * vnum (A.image vec) := by
  let m := mesh J
  letI : NeZero m := ⟨by unfold m mesh;positivity⟩
  let c := fun b : J → ZMod m => S.filter fun x => red m x = b
  let U : Finset (J → ZMod m) := univ
  obtain ⟨b,hb,hm⟩ := exists_max_image U (fun i => vnum ((c i).image vec)) univ_nonempty
  have ub : vnum (S.image vec) ≤ m^Fintype.card J * vnum ((c b).image vec) := by
    obtain ⟨B,hB,ho,he⟩ := (vertex_max (S.image vec)).1
    let g := fun i => B ∩ ((c i).image vec)
    have sub : B ⊆ U.biUnion g := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hB hy)
      exact mem_biUnion.mpr ⟨red m x,mem_univ _,mem_inter.mpr
        ⟨hy,mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)⟩⟩
    rw [← he]
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ U, vnum ((c b).image vec) := sum_le_sum fun i hi =>
        le_trans ((vertex_max _).2 (g i) inter_subset_right (sub_outer ho inter_subset_left)) (hm i hi)
      _ = _ := by simp [U,ZMod.card]
  have ne : (c b).Nonempty := by
    by_contra! hh
    have bad := (positive_v (hn.image vec)).trans_le ub
    have em : vnum (∅ : Finset (J → ℝ)) = 0 := by simp [vnum,outer]
    simp [hh,em] at bad
  obtain ⟨x,hx⟩ := ne
  exact ⟨c b,filter_subset _ _,⟨x,hx,fun _ hy =>
    (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm⟩,ub⟩
end Body
