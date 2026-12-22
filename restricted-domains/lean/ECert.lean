import EAll
import ELink
import ECone
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 2400000
variable {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype T] [Nonempty T]

def lowerFactor (I J : Type) [Fintype I] [Fintype J] (K F : ℕ) :=
  lossAll (Fintype.card I) F *
    ((mapCost (Option I) J K * mapCost (Option I) (Option I) K : ℕ):ℝ)
def upperFactor (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] (K M : ℕ) (A : ℝ) :=
  A * (dilation (Option I) M:ℝ)^(Fintype.card I + 1) * (tagCount (Option I):ℝ) *
    ((mapCost (Option I) (Option I) K * (Fintype.card (Option I)*K+1) * mapCost J (Option I) K : ℕ):ℝ)

theorem certified (D : Set (J → ℝ)) (q : J → ℕ) (hq : ∀ i, 0 < q i)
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
    {A : ℝ} (ha : Andrews (Fintype.card I + 1) A) :
    let P := fun i => price (b i) (fun j => padlen (W i j) (b i j)) (N i)
    ∃ (s : T → Finset I) (i : T), (∀ j t, P j (s j) ≤ P j t) ∧
      (∀ j, P j (s j) ≤ P i (s i)) ∧
      P i (s i) ≤ lowerFactor I J K F * cap D (rect q) ∧
      (cap D (rect q):ℝ) ≤ upperFactor I J K M A * P i (s i) * Fintype.card T := by
  intro P
  have aux (i : T) : ∃ s, (∀ t, P i s ≤ P i t) ∧
      P i s ≤ lowerFactor I J K F * cap (Z i) (rect q) ∧
      (cap (Z i) (rect q):ℝ) ≤ upperFactor I J K M A * P i s := by
    obtain ⟨s,hs,lo,hi⟩ := all_bounds (b i) (W i) (N i) F M (hn i) hf hm (hb i) (hw i)
      (U i) (hne i) (inn i) (out i) ha
    have pos (j) : 0 < sides (b i) (N i) j := by
      cases j with
      | none => exact hn i
      | some j => exact hb i j
    obtain ⟨a,d⟩ := bridge_bounds (bridge i) hq pos
    have ar := Nat.cast_le (α:=ℝ) |>.mpr a
    have dr := Nat.cast_le (α:=ℝ) |>.mpr d
    rw [Nat.cast_mul] at ar dr
    refine ⟨s,hs,?_,?_⟩
    · have lp : 0 ≤ lossAll (Fintype.card I) F := le_trans (by positivity) (le_max_right _ _)
      apply (lo.trans (mul_le_mul_of_nonneg_left ar lp)).trans
      unfold lowerFactor
      exact le_of_eq (by ring)
    apply (dr.trans (mul_le_mul_of_nonneg_right hi (by positivity))).trans
    unfold upperFactor P
    exact le_of_eq (by ring)
  choose s mn lo hi using aux
  obtain ⟨i,_,mx⟩ := exists_max_image univ (fun i => P i (s i)) univ_nonempty
  obtain ⟨j,mc,l,u⟩ := finite_cover D Z (rect q) cover inside
  refine ⟨s,i,mn,fun t => mx t (mem_univ _),?_,?_⟩
  · have lp : 0 ≤ lossAll (Fintype.card I) F := le_trans (by positivity) (le_max_right _ _)
    exact (lo i).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((mc i).trans l))
      (mul_nonneg lp (by positivity)))
  have ur := Nat.cast_le (α:=ℝ) |>.mpr u
  rw [Nat.cast_mul] at ur
  have ap := ha.1
  exact ur.trans (mul_le_mul_of_nonneg_right ((hi j).trans (mul_le_mul_of_nonneg_left
    (mx j (mem_univ _)) (by unfold upperFactor;positivity))) (by positivity))
end Sector
