import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators
namespace Reduction
open Finset
variable {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
-- X is the set of unit-volume products. extra restrictions on sizes are optional.
-- A permutation is represented by distinct zero-based ranks below the slot count.
def Split (allowed : ℝ → Prop) (p : X → ℕ) (m t H : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (job : I → X) (size : I → ℝ)
    (pos : I → ℕ) (machine : I → Fin m),
    Function.Surjective job ∧ Function.Injective pos ∧
    (∀ i, pos i < Fintype.card I) ∧ (∀ i, 0 < size i ∧ allowed (size i)) ∧
    (∀ x, ∑ i with job i = x, size i = 1) ∧
    Fintype.card X + Fintype.card I * t ≤ H ∧
    ∀ i, (↑((pos i+1)*(t+1)) : ℝ) +
      (∑ j, if pos j ≤ pos i then size j - 1 else 0) +
      (∑ j, if machine j = machine i ∧ pos i ≤ pos j then size j * p (job j) else 0) ≤ H

def Plain (p : X → ℕ) (m R H : ℕ) : Prop :=
  ∃ (pos : X → ℕ) (machine : X → Fin m), Function.Injective pos ∧
    (∀ i, pos i < Fintype.card X) ∧
    ∀ i, (pos i+1)*R +
      (∑ j, if machine j = machine i ∧ pos i ≤ pos j then p j else 0) ≤ H

theorem csum {I : Type} (s : Finset I) (f : I → ℕ) :
    (↑(∑ i ∈ s, f i) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => simp [h,ih]

theorem collapse {allowed : ℝ → Prop} (one : allowed 1) (p : X → ℕ)
    (m t B : ℕ) (lt : B < t) :
    Split allowed p m t (Fintype.card X*(t+1)+B) ↔
    Plain p m (t+1) (Fintype.card X*(t+1)+B) := by
  constructor
  · rintro ⟨I,inst,job,s,r,a,sur,inj,bd,_,vol,stage,time⟩
    let _ : Fintype I := inst
    have card : Fintype.card I = Fintype.card X := by
      have := Fintype.card_le_of_surjective job sur
      rw [Nat.mul_add,Nat.mul_one] at stage
      by_cases eq : Fintype.card I = Fintype.card X
      · exact eq
      have h := Nat.mul_le_mul_right t (show Fintype.card X+1 ≤ Fintype.card I by omega)
      rw [Nat.succ_mul] at h
      omega
    let e := Equiv.ofBijective job ((Fintype.bijective_iff_surjective_and_card job).mpr ⟨sur,card⟩)
    have unit (i : I) : s i = 1 := by
      have eq (j : I) : job j = job i ↔ j = i := e.injective.eq_iff
      have ee : univ.filter (fun j => job j = job i) = {i} := by
        ext j; simp only [mem_filter,mem_univ,true_and,mem_singleton]; exact eq j
      specialize vol (job i)
      rw [ee,sum_singleton] at vol
      exact vol
    refine ⟨r ∘ e.symm,a ∘ e.symm,inj.comp e.symm.injective,fun i => card ▸ bd (e.symm i),?_⟩
    intro i
    specialize time (e.symm i)
    simp only [unit,sub_self,ite_self,sum_const_zero,add_zero,one_mul] at time
    rw [← e.symm.sum_comp] at time
    have inv (j : X) : job (e.symm j) = j := e.apply_symm_apply _
    simp only [inv] at time
    simp only [Function.comp_apply]
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_add,csum,Nat.cast_ite,Nat.cast_zero] using time
  · rintro ⟨r,a,inj,bd,time⟩
    refine ⟨X,inferInstance,id,fun _ => 1,r,a,Function.surjective_id,inj,bd,
      fun _ => ⟨by norm_num,one⟩,fun x => by rw [sum_filter]; simp only [id_eq]; rw [sum_ite_eq']; simp,by rw [Nat.mul_add,Nat.mul_one]; omega,?_⟩
    intro i
    simp only [sub_self,ite_self,sum_const_zero,add_zero,one_mul,id]
    have h := (Nat.cast_le (α := ℝ)).mpr (time i)
    simpa only [Nat.cast_add,csum,Nat.cast_ite,Nat.cast_zero] using h
end Reduction
