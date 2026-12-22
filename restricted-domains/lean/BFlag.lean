import FiniteMax
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

def red (n : ℕ) (x : J → ℤ) : J → ZMod n := fun i => x i
def matZ (a : J → J → ℤ) : Matrix J J ℤ := Matrix.of fun i j => a j i
def lin (a : J → J → ℤ) := ((Int.castRingHom ℝ).mapMatrix (matZ a)).mulVecLin
theorem lin_eval (a : J → J → ℤ) (x : J → ℝ) :
    lin a x = ∑ i, x i • vec (a i) := by
  ext j
  simp [lin,Matrix.mulVec,dotProduct,matZ,vec,sum_apply,mul_comm]
def W (D : ℕ → Set (J → ℤ)) (k : ℕ) := Submodule.span (ZMod 2) (red 2 '' D k)
def rank (D : ℕ → Set (J → ℤ)) (k : ℕ) := Module.finrank (ZMod 2) (W D k)
def level (D : ℕ → Set (J → ℤ)) (T i : ℕ) :=
  ((range T).filter fun k => i < rank D k).card

theorem lift_basis (a : J → J → ℤ)
    (h : Submodule.span (ZMod 2) (Set.range (fun i => red 2 (a i))) = ⊤) :
    Function.Bijective (lin a) := by
  classical
  let F := Int.castRingHom (ZMod 2)
  let M := F.mapMatrix (matZ a)
  have sur : Function.Surjective M.mulVec := by
    change Function.Surjective M.mulVecLin
    rw [← LinearMap.range_eq_top,Matrix.range_mulVecLin]
    exact h
  have hn := ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_surjective_iff_isUnit.mp sur)).ne_zero
  have nz : (matZ a).det ≠ 0 := fun e => hn (by unfold M;rw [← RingHom.map_det,e,map_zero])
  have nu : IsUnit ((Int.castRingHom ℝ).mapMatrix (matZ a)) := by
    rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det,isUnit_iff_ne_zero]
    change ((matZ a).det : ℝ) ≠ 0
    exact_mod_cast nz
  exact ⟨Matrix.mulVec_injective_of_isUnit nu,Matrix.mulVec_surjective_iff_isUnit.mpr nu⟩

omit [DecidableEq J] in
theorem level_sum (D : ℕ → Set (J → ℤ)) (T : ℕ) (e : J ≃ Fin (Fintype.card J)) :
    ∑ i, level D T (e i) = ∑ k ∈ range T, rank D k := by
  have aux (k : ℕ) : ∑ i : J, (if (e i).val < rank D k then 1 else 0 : ℕ) = rank D k := by
    have hr : rank D k ≤ Fintype.card J := by
      unfold rank; exact (Submodule.finrank_le _).trans (Module.finrank_pi _).le
    rw [Equiv.sum_comp e (fun i => if i.val < rank D k then (1:ℕ) else 0)]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < rank D k then (1:ℕ) else 0)]
    rw [sum_boole]
    have he : ((range (Fintype.card J)).filter fun i => i < rank D k) = range (rank D k) := by
      ext i; simp;omega
    simp [he]
  have he (i : J) : level D T (e i) = ∑ k ∈ range T, (if (e i).val < rank D k then 1 else 0 : ℕ) := by simp [level,sum_boole]
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => aux k
end Body
