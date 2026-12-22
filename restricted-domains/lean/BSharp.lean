import BResult
import BCorners
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

variable {I : Type} [Fintype I] [DecidableEq I]
def fits (S : Finset (Option I → ℤ)) (q : Option I → ℕ) :=
  (∀ i, ∃ k : ℕ, q i = 2^k) ∧ (∀ i, q i ≤ q none) ∧
  ∃ a b, oddBasis a ∧ gridZ a b q ⊆ S

def scores (S : Finset (Option I → ℤ)) : Set ℝ :=
  {x | ∃ q, fits S q ∧ ∃ s, x = cost (fun i => q (some i)) (q none) s ∧
    ∀ t, x ≤ cost (fun i => q (some i)) (q none) t}

theorem score_lower (S : Finset (Option I → ℤ)) {x} (hx : x ∈ scores S) :
    x ≤ constD (Fintype.card I) * vnum (S.image vec) := by
  obtain ⟨q,⟨dy,mx,a,b,odd,sub⟩,s,rfl,low⟩ := hx
  have pos (i) : 0 < q i := by obtain ⟨k,h⟩ := dy i;rw [h];positivity
  obtain ⟨t,B,_,inc,ex,hi⟩ := lower_rect (fun i => q (some i)) (pos none)
    (fun i => pos (some i)) (fun i => mx (some i))
  have eq : sides (fun i => q (some i)) (q none) = q := by funext i; cases i <;> rfl
  rw [eq] at inc
  have vg := (grid_eq a b q (lift_basis a odd)).2
  have bound : B.card ≤ vnum (S.image vec) :=
    ((vertex_max (rect q)).2 B inc ex).trans (vg.ge.trans (mono_v (Finset.image_mono vec sub)))
  exact (low t).trans (hi.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr bound) (by unfold constD;positivity)))

theorem arbitrary_convex (K : Set (Option I → ℝ)) (cv : Convex ℝ K)
    (S : Finset (Option I → ℤ)) (points : ∀ x, x ∈ S ↔ vec x ∈ K) (hn : S.Nonempty)
    {C : ℝ} (ha : Andrews (Fintype.card I+1) C) :
    sSup (scores S) ≤ constD (Fintype.card I) * vnum (S.image vec) ∧
    (vnum (S.image vec):ℝ) ≤ (loss (Option I):ℝ) * (C * sSup (scores S)) := by
  obtain ⟨q,a,b,s,dy,mx,odd,sub,minim,_,hi⟩ := body_main K cv S points hn ha
  have m : cost (fun i => q (some i)) (q none) s ∈ scores S :=
    ⟨q,⟨dy,mx,a,b,odd,sub⟩,s,rfl,minim⟩
  have up := fun x hx => score_lower S (x:=x) hx
  refine ⟨csSup_le ⟨_,m⟩ up,hi.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_csSup ⟨_,up⟩ m) ha.1) (by positivity)
end Body
