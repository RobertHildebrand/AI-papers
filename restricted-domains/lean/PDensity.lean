import PCap
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Param
open Grid Body
set_option maxHeartbeats 1200000
variable {J N : Type} [Fintype J] [Fintype N]

def differences (A P : Finset (J → ℝ)) :=
  (A ×ˢ P).image (fun z => z.1-z.2)

theorem transfer (D : Set (J → ℝ)) (A P : Finset (J → ℝ)) :
    cap D A * P.card ≤ cap D P * (differences A P).card := by
  obtain ⟨X,sub,w,e⟩ := best D A
  rw [← e,← card_product]
  let f : (J → ℝ) × (J → ℝ) → (J → ℝ) := fun z => z.1-z.2
  apply card_le_mul_card_image_of_maps_to (f:=f) (fun z hz =>
    mem_image_of_mem _ (product_subset_product sub (Subset.refl P) hz))
  intro t _
  let S := (X ×ˢ P).filter fun z => f z = t
  have eq (z) (hz : z ∈ S) : z.1 = t + z.2 := sub_eq_iff_eq_add.mp (mem_filter.mp hz).2
  have inj : Set.InjOn Prod.snd (S : Set ((J → ℝ) × (J → ℝ))) := by
    intro x hx y hy h
    exact Prod.ext ((eq x hx).trans ((congrArg (t+·) h).trans (eq y hy).symm)) h
  change S.card ≤ cap D P
  rw [← card_image_of_injOn inj]
  apply cap_le
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).2
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨a,ha,sep⟩ := w _ (mem_product.mp (mem_filter.mp hz).1).1
  refine ⟨a,ha,?_⟩
  intro y hy ne
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have lt := sep v.1 (mem_product.mp (mem_filter.mp hv).1).1
    (fun h => ne (add_left_cancel ((eq z hz).symm.trans (h.trans (eq v hv)))))
  rw [eq v hv,eq z hz,map_add,map_add] at lt
  exact lt_of_add_lt_add_left lt
end Param
