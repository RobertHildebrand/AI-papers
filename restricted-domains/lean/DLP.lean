import DResult
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

theorem regions {M : Type} [Fintype M] (j : I) (q : I → ℕ) (N : ℕ) (hq : ∀ i, 0 < q i)
    (hn : 0 < N) (hm : ∀ i, i ≠ j → q i ≤ N)
    (c : Option I → M → ℤ) (U : Set (M → ℝ))
    (im : ∀ y, y ∈ rect (sides q N) ↔ ∃ x ∈ U, rep c x = y)
    {A : ℝ} (ha : Andrews (Fintype.card I + 1) A) :
    let b := trim j q N
    let l := spans j b
    let D := cube (some j)
    ∃ (X : Finset (M → ℝ)) (s : Finset I),
      X.Nonempty ∧ (∀ x ∈ X, x ∈ U) ∧ (∀ t, price b l N s ≤ price b l N t) ∧
      price b l N s ≤ lossC (Fintype.card I) * (criticalRegions X c D).ncard ∧
      ((criticalRegions X c D).ncard:ℝ) ≤ A * (factor (Option I):ℝ)^(Fintype.card I + 1) *
        price b l N s * ((Fintype.card (Option I):ℝ)+1) ∧
      ∀ Y : Finset (M → ℝ), Y.Nonempty → (∀ y ∈ Y, y ∈ U) →
        (criticalRegions Y c D).ncard ≤ (criticalRegions X c D).ncard := by
  intro b l D
  have hD : (intrinsicInterior ℝ D).Nonempty := by
    refine ⟨_,cube_in (some j) (fun i => if i = some j then 1 else 1/2) (by simp) ?_⟩
    intro i hi; norm_num [hi]
  have hpos (i : Option I) : 0 < sides q N i := by
    cases i with
    | none => exact hn
    | some i => exact hq i
  have hr : (rect (sides q N)).Nonempty := ⟨_,(mem_rect _).mpr ⟨fun _ => 0,hpos,rfl⟩⟩
  obtain ⟨X,hX,hU,hcap,ub⟩ := fixed_exact c D hD U _ hr im
  obtain ⟨s,mn,lo,hi⟩ := cube_bounds j q N hq hn hm ha
  refine ⟨X,s,hX,hU,mn,?_,?_,?_⟩
  · rw [hcap];exact lo
  · rw [hcap];exact hi
  · intro Y hY hu; rw [hcap]; exact ub Y hY hu
end Sector
