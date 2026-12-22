import BSharp
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
variable {I : Type} [Fintype I] [DecidableEq I]

theorem bounded_convex (K : Set (Option I → ℝ)) (cv : Convex ℝ K)
    (R : ℕ) (box : ∀ y ∈ K, ∀ i, -(R:ℝ) ≤ y i ∧ y i ≤ (R:ℝ))
    {C : ℝ} (ha : Andrews (Fintype.card I+1) C) :
    ∃ S : Finset (Option I → ℤ), (∀ x, x ∈ S ↔ vec x ∈ K) ∧
      sSup (scores S) ≤ constD (Fintype.card I) * vnum (S.image vec) ∧
      (vnum (S.image vec):ℝ) ≤ (loss (Option I):ℝ) * (C * sSup (scores S)) := by
  let U := Finset.Icc (-(R:ℤ)) (R:ℤ)
  let B := (univ : Finset (Option I → ↥U)).image (fun x i => (x i).val)
  let S := B.filter (fun x => vec x ∈ K)
  have pts : ∀ x, x ∈ S ↔ vec x ∈ K := by
    intro x
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    have hx (i) : x i ∈ U := by
      apply mem_Icc.mpr
      have b := box (vec x) h i
      unfold vec at b
      exact_mod_cast b
    exact mem_image.mpr ⟨fun i => ⟨x i,hx i⟩,mem_univ _,rfl⟩
  refine ⟨S,pts,?_⟩
  by_cases hn : S.Nonempty
  · exact arbitrary_convex K cv S pts hn ha
  have emp : scores S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨q,⟨dy,_,a,b,_,sub⟩,_⟩ := hx
    have pos (i) : 0 < q i := by obtain ⟨k,h⟩ := dy i;rw [h];positivity
    let z : Pts q := fun i => ⟨0,pos i⟩
    exact hn ⟨_,sub (mem_image_of_mem _ (mem_univ z))⟩
  rw [emp,Real.sSup_empty,not_nonempty_iff_eq_empty.mp hn]
  simp [vnum,outer]
end Body
