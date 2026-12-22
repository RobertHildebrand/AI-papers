import BScale
import BCompare
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

def oddBasis (a : J → J → ℤ) := Submodule.span (ZMod 2) (Set.range (fun i => red 2 (a i))) = ⊤
def loss (J : Type) [Fintype J] := (mesh J)^Fintype.card J * (4*mesh J)^Fintype.card J

theorem reduction (S : Finset (J → ℤ)) (sat : closedZ S) (hn : S.Nonempty)
    (hd : 0 < Fintype.card J) (j : J) :
    ∃ (q : J → ℕ) (a : J → J → ℤ) (b : J → ℤ),
      (∀ i, ∃ k : ℕ, q i = 2^k) ∧ (∀ i, q i ≤ q j) ∧ oddBasis a ∧
      gridZ a b q ⊆ S ∧ vnum (rect q) ≤ vnum (S.image vec) ∧
      vnum (S.image vec) ≤ loss J * vnum (rect q) := by
  obtain ⟨A,sub,⟨x,hx,same⟩,ub⟩ := partition_bound S hn hd
  obtain ⟨T,stop⟩ := stop_exists (addZ S S) (4*mesh J) (by unfold mesh;positivity)
  let g := Fintype.equivFin J
  let e := g.trans (Equiv.swap (g j) ⟨0,hd⟩)
  have zero : (e j).val = 0 := by simp [e]
  obtain ⟨a,b,ha,hb,hl,hu⟩ := local_boxes S A sat sub hx same hd T e stop
  refine ⟨counts A T e,a,b,fun i => ⟨level (dirs A) T (e i),rfl⟩,?_,ha,hb,hl,?_⟩
  · intro i
    apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
    unfold level
    apply card_le_card
    exact fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,lt_of_le_of_lt
      (show (e j).val ≤ (e i).val by rw [zero];exact Nat.zero_le _) (mem_filter.mp hk).2⟩
  · unfold loss
    rw [mul_assoc]
    exact ub.trans (Nat.mul_le_mul_left _ hu)

variable {I : Type} [Fintype I] [DecidableEq I]
theorem body_main (K : Set (Option I → ℝ)) (cv : Convex ℝ K)
    (S : Finset (Option I → ℤ)) (points : ∀ x, x ∈ S ↔ vec x ∈ K) (hn : S.Nonempty)
    {C : ℝ} (ha : Andrews (Fintype.card I+1) C) :
    ∃ (q : Option I → ℕ) (a : Option I → Option I → ℤ) (b : Option I → ℤ) (s : Finset I),
      (∀ i, ∃ k : ℕ, q i = 2^k) ∧ (∀ i, q i ≤ q none) ∧ oddBasis a ∧
      gridZ a b q ⊆ S ∧ (∀ t, cost (fun i => q (some i)) (q none) s ≤
        cost (fun i => q (some i)) (q none) t) ∧
      cost (fun i => q (some i)) (q none) s ≤ constD (Fintype.card I)*vnum (S.image vec) ∧
      (vnum (S.image vec):ℝ) ≤ (loss (Option I):ℝ) *
        (C * cost (fun i => q (some i)) (q none) s) := by
  have sat : closedZ S := by
    intro x hx
    apply (points x).mpr
    refine convexHull_min ?_ cv hx
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact (points _).mp hw
  obtain ⟨q,a,b,dy,mx,odd,incl,lo,hi⟩ := reduction S sat hn Fintype.card_pos none
  have pos (i) : 0 < q i := by obtain ⟨k,h⟩ := dy i;rw [h];positivity
  obtain ⟨s,hs,l,u⟩ := scale_of_box q pos mx ha
  refine ⟨q,a,b,s,dy,mx,odd,incl,hs,l.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr lo) (by unfold constD;positivity)),?_⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr hi
  rw [Nat.cast_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left u (by positivity))
end Body
