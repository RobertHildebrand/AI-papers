import ECert
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 2400000
variable {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype T] [Nonempty T]

theorem certified_regions {L : Type} [Fintype L] (D : Set (J → ℝ)) (q : J → ℕ) (hq : ∀ i, 0 < q i)
    (Z : T → Set (J → ℝ)) (V U : T → Set (Option I → ℝ))
    (p c : T → Option I → ℕ) (b W : T → I → ℕ) (N : T → ℕ)
    (K M F : ℕ) (hm : 0 < M) (hf : 0 < F)
    (cover : ∀ r ∈ intrinsicInterior ℝ D, ∃ i, r ∈ closure (rays (Z i)))
    (inside : ∀ i, intrinsicInterior ℝ (Z i) ⊆ closure (rays D))
    (bridge : ∀ i, bridgeData (Z i) (U i) q (sides (b i) (N i)) (V i) (p i) (c i) K)
    (hn : ∀ i, 0 < N i) (hb : ∀ i j, 0 < b i j)
    (hw : ∀ i j, b i j ≤ W i j ∧ W i j ≤ N i)
    (hne : ∀ i, (intrinsicInterior ℝ (U i)).Nonempty)
    (inn : ∀ i, broad (U i) (W i) (N i) F)
    (out : ∀ i, narrow (U i) (b i) (W i) (N i) M)
    (obj : J → L → ℤ) (G : Set (L → ℝ)) (hd : (intrinsicInterior ℝ D).Nonempty)
    (im : ∀ y, y ∈ rect q ↔ ∃ x ∈ G, rep obj x = y)
    {A : ℝ} (ha : Andrews (Fintype.card I + 1) A) :
    let P := fun i => price (b i) (fun j => padlen (W i j) (b i j)) (N i)
    ∃ (X : Finset (L → ℝ)) (s : T → Finset I) (i : T),
      X.Nonempty ∧ (∀ x ∈ X, x ∈ G) ∧
      (∀ Y : Finset (L → ℝ), Y.Nonempty → (∀ x ∈ Y, x ∈ G) →
        (criticalRegions Y obj D).ncard ≤ (criticalRegions X obj D).ncard) ∧ (∀ j t, P j (s j) ≤ P j t) ∧
      (∀ j, P j (s j) ≤ P i (s i)) ∧
      P i (s i) ≤ lowerFactor I J K F * (criticalRegions X obj D).ncard ∧
      ((criticalRegions X obj D).ncard:ℝ) ≤ upperFactor I J K M A * P i (s i) * Fintype.card T := by
  intro P
  obtain ⟨s,i,mn,mx,lo,hi⟩ := certified D q hq Z V U p c b W N K M F hm hf cover inside bridge
    hn hb hw hne inn out ha
  have pos : (rect q).Nonempty := ⟨_,(mem_rect _).mpr ⟨fun _ => 0,hq,rfl⟩⟩
  obtain ⟨X,hX,hG,eq,ub⟩ := fixed_exact obj D hd G _ pos im
  refine ⟨X,s,i,hX,hG,?_,mn,mx,?_,?_⟩
  · rw [eq];exact ub
  · rw [eq];exact lo
  · rw [eq];exact hi
end Sector
