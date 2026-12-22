import BPlace
import BParity
import BPartition
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

def closedZ (S : Finset (J → ℤ)) := ∀ z, vec z ∈ cloud S → z ∈ S
def counts (A : Finset (J → ℤ)) (T : ℕ) (e : J ≃ Fin (Fintype.card J)) :=
  fun i => 2^level (dirs A) T (e i)
theorem local_boxes (S A : Finset (J → ℤ)) (sat : closedZ S) (sub : A ⊆ S)
    {x} (hx : x ∈ A) (same : ∀ y ∈ A, red (mesh J) y = red (mesh J) x)
    (hd : 0 < Fintype.card J) (T : ℕ) (e : J ≃ Fin (Fintype.card J))
    (stop : Set.InjOn (red (4*mesh J*2^T)) (addZ S S : Set (J → ℤ))) :
    let q := counts A T e
    ∃ a b, Submodule.span (ZMod 2) (Set.range (fun i => red 2 (a i))) = ⊤ ∧ gridZ a b q ⊆ S ∧
      vnum (rect q) ≤ vnum (S.image vec) ∧
      vnum (A.image vec) ≤ (4*mesh J)^Fintype.card J * vnum (rect q) := by
  intro q
  let w := fun i => level (dirs A) T (e i)
  obtain ⟨a,ha,ha'⟩ := parity_basis e (dirs A) (decreasing A) T
  obtain ⟨b,hb⟩ := place A hx same hd a w ha'
  let P := gridZ a b q
  have ps : P ⊆ S := fun z hz => sat z (convexHull_mono (𝕜:=ℝ)
    (show (↑(A.image vec) : Set (J → ℝ)) ⊆ ↑(S.image vec) from fun _ h => Finset.image_mono vec sub h) (hb z hz))
  obtain ⟨pc,pv⟩ := grid_eq a b q (lift_basis a ha)
  have pr : P.card = 2^(∑ j ∈ range T, rank (dirs A) j) := by
    rw [← level_sum (dirs A) T e,← prod_pow_eq_pow_sum]
    exact pc
  refine ⟨a,b,ha,ps,pv.ge.trans (mono_v (Finset.image_mono vec ps)),?_⟩
  have subS : addZ A P ⊆ addZ S S := Finset.image_mono _ (product_subset_product sub ps)
  have cen := cloud_census A (addZ A P) T hd (stop.mono subS) (by
    intro z hz
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp h
    change (1/2:ℝ) • vec (u+v) ∈ _
    rw [vadd,smul_add]
    exact cv_cloud A (in_cloud hu) (hb v hv) (by norm_num) (by norm_num) (by norm_num))
  rw [← pr] at cen
  obtain ⟨B,hB,ho,he⟩ := (vertex_max (A.image vec)).1
  have h := average_v B (P.image vec) ho
  have hsum : sums B (P.image vec) ⊆ (addZ A P).image vec := by
    rw [← real_sum]
    exact Finset.image_mono _ (product_subset_product hB (Subset.refl _))
  have hcard := (card_le_card hsum).trans (card_image_le.trans cen)
  have bound := h.trans (Nat.mul_le_mul_left _ hcard)
  rw [card_image_of_injective _ vinj,he,show vnum (P.image vec) = vnum (rect q) from pv] at bound
  have hp : P.card > 0 := by rw [pr]; positivity
  apply Nat.le_of_mul_le_mul_right _ hp
  exact bound.trans_eq (by ring)
end Body
