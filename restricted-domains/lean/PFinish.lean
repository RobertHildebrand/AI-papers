import PSafe
import PExact
import PDirected
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Param
open Grid Body
set_option maxHeartbeats 260000
variable {J N : Type} [Fintype J] [Fintype N]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem matching (K : Set (Option I → ℝ)) (cv : Convex ℝ K)
    (S : Finset (Option I → ℤ)) (pts : ∀ x, x ∈ S ↔ vec x ∈ K) (hn : S.Nonempty)
    (c : Option I → N → ℤ) (U : Set (N → ℝ)) (j : Option I)
    (im : ∀ y, y ∈ S.image vec ↔ ∃ x ∈ U, rep c x = y)
    {C : ℝ} (ha : Andrews (Fintype.card I+1) C) :
    ∃ A : Finset (N → ℝ), A.Nonempty ∧ (∀ x ∈ A, x ∈ U) ∧
      sSup (scores S) ≤ constD (Fintype.card I) *
        (2 * ((criticalRegions A c (chart j false)).ncard:ℝ)) ∧
      ∀ B : Finset (N → ℝ), B.Nonempty → (∀ x ∈ B, x ∈ U) →
        (criticalRegions B c (chart j false)).ncard ≤ (criticalRegions A c (chart j false)).ncard ∧
        ((criticalRegions B c (chart j false)).ncard:ℝ) ≤
          (loss (Option I):ℝ) * (C * sSup (scores S)) := by
  have hd : (intrinsicInterior ℝ (chart j false)).Nonempty :=
    ⟨fun _ => 1,plane_in j rfl⟩
  obtain ⟨A,hA,hu,he,ub⟩ := fixed_exact c _ hd U _ (hn.image vec) im
  obtain ⟨q,a,b,s,dy,mx,odd,sub,minim,_,_⟩ := body_main K cv S pts hn ha
  have m : cost (fun i => q (some i)) (q none) s ∈ scores S :=
    ⟨q,⟨dy,mx,a,b,odd,sub⟩,s,rfl,minim⟩
  refine ⟨A,hA,hu,?_,?_⟩
  · rw [he]
    exact csSup_le ⟨_,m⟩ (fun _ hx => grid_score S j hx)
  · intro B hB hs
    refine ⟨(ub B hB hs).trans_eq he.symm,?_⟩
    exact (Nat.cast_le.mpr ((ub B hB hs).trans (cap_upper _ _))).trans
      (arbitrary_convex K cv S pts hn ha).2

def idrows (i j : J) : ℤ := if i = j then 1 else 0

theorem rep_ident (x : J → ℝ) : rep idrows x = x := by
  ext i
  simp [rep,form,vec,idrows]

theorem canonical (K : Set (Option I → ℝ)) (cv : Convex ℝ K)
    (S : Finset (Option I → ℤ)) (pts : ∀ x, x ∈ S ↔ vec x ∈ K) (hn : S.Nonempty)
    (j : Option I) {C : ℝ} (ha : Andrews (Fintype.card I+1) C) :
    ∃ A : Finset (Option I → ℝ), A.Nonempty ∧ A ⊆ S.image vec ∧
      sSup (scores S) ≤ constD (Fintype.card I) *
        (2 * ((criticalRegions A idrows (chart j false)).ncard:ℝ)) ∧
      ∀ B : Finset (Option I → ℝ), B.Nonempty → B ⊆ S.image vec →
        ((criticalRegions B idrows (chart j false)).ncard:ℝ) ≤
          (loss (Option I):ℝ) * (C * sSup (scores S)) := by
  obtain ⟨A,hA,hu,lo,ub⟩ := matching K cv S pts hn idrows (↑(S.image vec)) j
    (by intro y; simp [rep_ident]) ha
  exact ⟨A,hA,fun _ hx => hu _ hx,lo,fun B hB hs => (ub B hB (fun _ h => hs h)).2⟩
end Param
