import Supplement
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {J N : Type} [Fintype J] [Fintype N]

def criticalRegions (A : Finset (N → ℝ)) (c : J → N → ℤ) (D : Set (J → ℝ)) :=
  region A c D '' critical A c D

theorem regions_equal (A : Finset (N → ℝ)) (c : J → N → ℤ) (D : Set (J → ℝ)) :
    (criticalRegions A c D).ncard = (critical A c D).ncard := by
  apply Set.InjOn.ncard_image
  intro F hF G hG e
  obtain ⟨t,ht,et⟩ := hF.2
  obtain ⟨u,hu,eu⟩ := hG.2
  have ft := intrinsicInterior_subset ht
  have gu := intrinsicInterior_subset hu
  rw [e] at ft
  rw [← e] at gu
  exact Set.Subset.antisymm (eu ▸ gu.2) (et ▸ ft.2)

theorem covering_size (K : ℕ) (Q : J → ℕ) (f : (N → Fin (K+1)) → J → ℝ)
    (h : rect Q ⊆ univ.image f) : ∏ i, Q i ≤ (K+1)^Fintype.card N := by
  rw [← rect_card]
  apply (card_le_card h).trans
  exact card_image_le.trans (by simp)

theorem small_doubling {A : Finset (J → ℝ)} {n : ℕ} (hr : Rounds A n)
    {K : ℝ} (h : ((sums A A).card : ℝ) ≤ K*A.card) :
    (A.card:ℝ) ≤ (n:ℝ) * vnum A ∧ (n:ℝ) * vnum A ≤ K*A.card := by
  obtain ⟨a,b⟩ := peeling_product hr A
  exact ⟨by exact_mod_cast a,le_trans (by exact_mod_cast b) h⟩

end Grid
#print axioms Grid.regions_equal
#print axioms Grid.covering_size
#print axioms Grid.small_doubling
