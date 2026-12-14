import Minkowski.Rigidity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole

namespace Minkowski
variable {ι : Type*}
def LocallyFinitePoints (V : Set (Vec ι)) :=
  ∀ B : Vec ι, {x : Vec ι | x ∈ V ∧ ∀ i, |x i| ≤ B i}.Finite

def Generates (V : Set (Vec ι)) :=
  ∀ x : Vec ι, ∃ (r : ℕ) (w : Fin r → Vec ι) (c : Fin r → ℝ),
    (∀ j, w j ∈ V) ∧ (∀ j, 0 ≤ c j) ∧ ∀ i, x i = ∑ j, c j * w j i

def Closed (V : Set (Vec ι)) := ∀ x ∈ V, ∀ y ∈ V, x+y ∈ V
variable {V : Set (Vec ι)}

theorem Closed.times (ha : Closed V) (h0 : (0 : Vec ι) ∈ V) {x : Vec ι}
    (hx : x ∈ V) (n : ℕ) : (fun i => (n : ℝ) * x i) ∈ V := by
  induction n with
  | zero => simp only [Nat.cast_zero,zero_mul]; exact h0
  | succ n ih =>
    convert ha _ ih x hx using 1
    funext i
    simp [add_mul]

theorem Closed.combo (ha : Closed V) (h0 : (0 : Vec ι) ∈ V)
    {r : ℕ} (w : Fin r → Vec ι) (hw : ∀ j, w j ∈ V) (a : Fin r → ℕ) (s : Finset (Fin r)) :
    (fun i => ∑ j ∈ s, (a j : ℝ) * w j i) ∈ V := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact h0
  | @insert j s hj ih =>
    convert ha _ (ha.times h0 (hw j) (a j)) _ ih using 1
    funext i
    simp [Finset.sum_insert hj]

theorem inverse_with_zero (ha : Closed V) (h0 : (0 : Vec ι) ∈ V)
    (hf : LocallyFinitePoints V) (hg : Generates V) (v : Vec ι) (hv : v ∈ V) : -v ∈ V := by
  obtain ⟨r,w,c,hw,hc,hrep⟩ := hg (-v)
  let a (n : ℕ) (j : Fin r) := ⌊(n:ℝ) * c j⌋₊
  let u (n : ℕ) : Vec ι := fun i => (n:ℝ)*v i + ∑ j, (a n j:ℝ)*w j i
  let B : Vec ι := fun i => ∑ j, |w j i|
  let S := {x : Vec ι | x ∈ V ∧ ∀ i, |x i| ≤ B i}
  have hu (n : ℕ) : u n ∈ S := by
    refine ⟨ha _ (ha.times h0 hv n) _ (ha.combo h0 w hw (a n) Finset.univ),?_⟩
    intro i
    have h := hrep i
    change -v i = _ at h
    have e : u n i = ∑ j, ((a n j:ℝ) - n*c j)*w j i := by
      simp only [u, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h]
      ring
    rw [e]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    have low : (a n j:ℝ) ≤ n*c j := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hc j))
    have high : (n:ℝ)*c j < (a n j:ℝ)+1 := Nat.lt_floor_add_one _
    have bound : |(a n j:ℝ) - n*c j| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    exact mul_le_of_le_one_left (abs_nonneg _) bound
  let _ : Finite S := Set.finite_coe_iff.mpr (hf B)
  obtain ⟨m,n,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨u n,hu n⟩ : S))
  have repeatU : ∃ m n : ℕ, m < n ∧ u m = u n := by
    have e : u m = u n := congrArg Subtype.val he
    exact (lt_or_gt_of_ne hne).elim (fun h => ⟨m,n,h,e⟩) (fun h => ⟨n,m,h,e.symm⟩)
  obtain ⟨m,n,lt,eq⟩ := repeatU
  have le : m + 1 ≤ n := lt
  convert ha _ (ha.times h0 hv (n-(m+1))) _
    (ha.combo h0 w hw (fun j => a n j - a m j) Finset.univ) using 1
  funext i
  have h := congrFun eq i
  have mono (j : Fin r) : a m j ≤ a n j :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lt.le) (hc j))
  simp only [u] at h
  simp only [Pi.neg_apply,Pi.add_apply,Nat.cast_sub le,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (mono _),sub_mul,Finset.sum_sub_distrib]
  linarith

theorem vertex_group (ha : Closed V) (hf : LocallyFinitePoints V) (hg : Generates V)
    (hne : V.Nonempty) : (0 : Vec ι) ∈ V ∧ ∀ v ∈ V, -v ∈ V := by
  let W := insert (0 : Vec ι) V
  have add : Closed W := by
    rintro x (rfl|hx) y hy
    · simpa using hy
    rcases hy with rfl|hy
    · simpa using (show x ∈ W from Or.inr hx)
    · exact Or.inr (ha _ hx _ hy)
  have gen : Generates W := by
    intro x
    obtain ⟨r,w,c,hw,hc,h⟩ := hg x
    exact ⟨r,w,c,fun j => Or.inr (hw j),hc,h⟩
  have fin : LocallyFinitePoints W := by
    intro B
    apply ((hf B).insert 0).subset
    rintro x ⟨hx,b⟩
    exact hx.imp_right (fun h => ⟨h,b⟩)
  have zero : (0 : Vec ι) ∈ V := by
    obtain ⟨x,hx⟩ := hne
    rcases inverse_with_zero add (Or.inl rfl) fin gen x (Or.inr hx) with e|h
    · rwa [show x = 0 from neg_eq_zero.mp e] at hx
    · simpa using ha _ hx _ h
  exact ⟨zero,inverse_with_zero ha zero hf hg⟩
end Minkowski
