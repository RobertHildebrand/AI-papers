import Base
import Mathlib.Tactic.LinearCombination
open Filter Topology Set
noncomputable section
namespace Slope
variable {k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev Idx (k : ℕ) := Option (Fin k)
abbrev Forms (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :=
  Idx k → V →ₗ[ℝ] ℝ
def Wins (g : Forms V k) (i : Idx k) (x : V) := ∀ j, g j x ≤ g i x
def D (g : Forms V k) : V →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi fun j => g (some j) - g none
theorem coord (g : Forms V k) (x : V) (j : Fin k) :
    D g x j = g (some j) x - g none x := rfl
theorem peak (g : Forms V k) (sur : Function.Surjective (D g)) (i : Idx k) :
    ∃ x, ∀ j, j ≠ i → g j x < g i x := by
  cases i with
  | none =>
    obtain ⟨x,h⟩ := sur (fun _ => -1)
    refine ⟨x, ?_⟩
    rintro (_|j) ne
    · contradiction
    have a := congrFun h j
    rw [coord] at a
    linarith
  | some i =>
    obtain ⟨x,h⟩ := sur (fun j => if j = i then 1 else 0)
    have a := congrFun h i
    simp only [coord, ite_true] at a
    refine ⟨x, ?_⟩
    rintro (_|j) ne
    · linarith
    have b := congrFun h j
    rw [coord,ite_eq_right (show j ≠ i by simpa using ne)] at b
    linarith

theorem rigid (g q : Forms V k) (sur : Function.Surjective (D g))
    (tie : ∀ x i j, Wins g i x → Wins g j x → q i x = q j x) :
    ∃ (c : ℝ) (a : V →ₗ[ℝ] ℝ), ∀ i x, q i x = c * g i x + a x := by
  obtain ⟨u,hu⟩ := sur (fun _ => 1)
  have U (i : Fin k) : g (some i) u - g none u = 1 := congrFun hu i
  have win (i : Fin k) : Wins g (some i) u := by
    rintro (_|j)
    · linarith [U i]
    · linarith [U i,U j]
  obtain ⟨c,hc⟩ : ∃ c : ℝ, ∀ i : Fin k, q (some i) u - q none u = c := by
    by_cases h : Nonempty (Fin k)
    · obtain ⟨i⟩ := h
      exact ⟨_,fun j => congrArg (fun z => z - q none u) (tie u _ _ (win j) (win i))⟩
    · exact ⟨0, fun j => (h ⟨j⟩).elim⟩
  refine ⟨c,q none - c • g none,?_⟩
  rintro (_|i) x
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have zero (y : V) (hy : D g y i = 0) : q (some i) y = q none y := by
    have T (z : V) (hi : D g z i = 0) (hn : ∀ j, D g z j ≤ 0) :
        q (some i) z = q none z := by
      have w : Wins g none z := by
        rintro (_|j)
        · exact le_rfl
        · exact sub_nonpos.mp (hn j)
      exact tie z _ _ (fun j => (w j).trans (sub_eq_zero.mp hi).ge) w
    obtain ⟨v,hv⟩ := sur (fun j => min 0 (D g y j))
    have vi : D g v i = 0 := by simp [hv,hy]
    have a := T v vi (fun j => by rw [hv]; exact min_le_left _ _)
    have b := T (v-y) (by simp [vi,hy]) (fun j => by
      rw [map_sub,Pi.sub_apply,hv]; exact sub_nonpos.mpr (min_le_right _ _))
    simp only [map_sub] at b
    linarith
  have e := zero (x - (D g x i) • u) (by rw [map_sub,map_smul,Pi.sub_apply,
    Pi.smul_apply,hu,smul_eq_mul,mul_one,sub_self])
  simp only [map_sub,map_smul,smul_eq_mul,coord] at e
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination e + (g (some i) x - g none x) * hc i
end Slope
