import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Finite tilt method. All counting is over finite types. -/
noncomputable section
open Finset
namespace Grid
variable {K I X Ω : Type} [Field K] [Fintype K] [Fintype Ω] [Fintype X] [Fintype I]

/-- A translation of the sample space increases f by t and leaves g invariant. -/
theorem average (f : Ω → K) (g : Ω → ℝ) (w : K → ℝ)
    (shift : ∀ t : K, ∃ e : Ω ≃ Ω, ∀ s, f (e s) = f s + t ∧ g (e s) = g s) :
    (Fintype.card K : ℝ) * (∑ s, w (f s) * g s) =
    (∑ t, w t) * ∑ s, g s := by
  have h (t : K) : (∑ s, w (f s) * g s) = ∑ s, w (f s + t) * g s := by
    obtain ⟨e,he⟩ := shift t
    rw [← Equiv.sum_comp e (fun s => w (f s) * g s)]
    exact sum_congr rfl fun s _ => by simp only [(he s).1,(he s).2]
  calc
    _ = ∑ _t : K, ∑ s, w (f s) * g s := by simp
    _ = ∑ t : K, ∑ s, w (f s + t) * g s := sum_congr rfl fun t _ => h t
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro s _
      rw [← sum_mul]
      exact congrArg (· * g s) (Equiv.sum_comp (Equiv.addLeft (f s)) w)

abbrev Sample (I K : Type) := (I → K) × K
def residue (x : I → K) (c : K) (s : Sample I K) :=
  c + (∑ i, s.1 i * x i) + s.2

omit [Fintype K] in
theorem shiftPair (x y : I → K) (c d : K) (hne : x ≠ y) (t : K) :
    ∃ e : Sample I K ≃ Sample I K, ∀ s,
      residue x c (e s) = residue x c s + t ∧ residue y d (e s) = residue y d s := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! h
    exact hne (funext h)
  let u := t / (x j - y j)
  let a : I → K := fun i => if i = j then u else 0
  refine ⟨Equiv.addRight (a,-u*y j), fun s => ?_⟩
  have eq (z : I → K) (b : K) :
      residue z b (s + (a,-u*y j)) = residue z b s + u*(z j-y j) := by
    simp [residue, a, add_mul, sum_add_distrib, ite_mul]
    ring
  have hu : u*(x j-y j) = t := div_mul_cancel₀ _ (sub_ne_zero.mpr hj)
  simp only [Equiv.coe_addRight, eq, hu, sub_self, mul_zero, add_zero, and_self]

def flag (S : Finset K) (t : K) : ℝ := by classical exact if t ∈ S then 1 else 0

omit [Field K] in
theorem flag_sum (S : Finset K) : ∑ t, flag S t = (S.card : ℝ) := by
  classical
  simp [flag]

/-- Isolated marked points in the neighborhood system. -/
def good (N : X → Finset X) (S : Finset K) (f : X → Ω → K) (s : Ω) : Finset X := by
  classical
  exact univ.filter fun x => f x s ∈ S ∧ ∀ y ∈ N x, f y s ∉ S

omit [Field K] [Fintype K] in
theorem isolate [Nonempty Ω] (N : X → Finset X) (S : Finset K) (f : X → Ω → K)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hN : ∀ x, (N x).card * ρ ≤ (1:ℝ)/2)
    (one : ∀ x, ∑ s, flag S (f x s) = ρ * Fintype.card Ω)
    (two : ∀ x, ∀ y ∈ N x, ∑ s, flag S (f x s) * flag S (f y s) =
       ρ * (ρ * Fintype.card Ω)) :
    ∃ s, (Fintype.card X : ℝ) * (ρ / 2) ≤ (good N S f s).card := by
  classical
  let w := fun x s => flag S (f x s)
  let score := fun x s => w x s - ∑ y ∈ N x, w x s * w y s
  have hscore (x : X) : (Fintype.card Ω : ℝ) * (ρ / 2) ≤ ∑ s, score x s := by
    unfold score w
    rw [sum_sub_distrib, one, sum_comm]
    rw [sum_congr (s₂ := N x) rfl (fun y hy => two x y hy), sum_const, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (hN x) (show 0 ≤ ρ * (Fintype.card Ω : ℝ) by positivity)]
  have bound (s : Ω) : ∑ x, score x s ≤ ((good N S f s).card : ℝ) := by
    suffices h : ∑ x, score x s ≤ ∑ x, (if x ∈ good N S f s then (1:ℝ) else 0) by
      simpa [← sum_filter] using h
    apply sum_le_sum
    intro x _
    have hpos (y : X) : 0 ≤ w x s * w y s := by
      simp only [w, flag]; split <;> split <;> norm_num
    have hp := sum_nonneg (s := N x) (fun y _ => hpos y)
    by_cases hx : f x s ∈ S
    · have hw : w x s = 1 := by simp [w,flag,hx]
      by_cases hy : ∀ y ∈ N x, f y s ∉ S
      · have hm : x ∈ good N S f s := by simpa [good,hx] using hy
        rw [if_pos hm]; unfold score; linarith
      · push Not at hy
        obtain ⟨y,hy,hs⟩ := hy
        have hl := single_le_sum (f := fun z => w x s * w z s) (fun z _ => hpos z) hy
        have he : w x s * w y s = 1 := by simp [w,flag,hx,hs]
        unfold score; split <;> linarith
    · have hw : w x s = 0 := by simp [w,flag,hx]
      unfold score; split <;> linarith
  by_contra! bad
  have low := sum_le_sum (s := univ) (fun x _ => hscore x)
  rw [sum_comm (f := score)] at low
  have high := sum_lt_sum_of_nonempty univ_nonempty (fun s _ => (bound s).trans_lt (bad s))
  simp only [sum_const,card_univ,nsmul_eq_mul] at low high
  linarith

theorem finite_tilt (x : X → I → K) (inj : Function.Injective x) (c : X → K)
    (N : X → Finset X) (irr : ∀ z, z ∉ N z) (S : Finset K)
    (ρ : ℝ) (dens : ρ * Fintype.card K = (S.card : ℝ)) (hρ : 0 ≤ ρ)
    (sparse : ∀ z, (N z).card * ρ ≤ (1:ℝ)/2) :
    ∃ s : Sample I K, (Fintype.card X : ℝ) * (ρ / 2) ≤
       (good N S (fun z => residue (x z) (c z)) s).card := by
  classical
  have hk : (0:ℝ) < Fintype.card K := by positivity
  let f := fun z => residue (x z) (c z)
  have one (z : X) : ∑ s, flag S (f z s) = ρ * Fintype.card (Sample I K) := by
    have a := average (f z) (fun _ => 1) (flag S) (by
      intro t
      refine ⟨Equiv.addRight (0,t), fun s => ⟨?_,rfl⟩⟩
      simp [f,residue,add_assoc])
    simp only [mul_one, flag_sum, sum_const, card_univ, nsmul_eq_mul, ← dens] at a
    apply mul_left_cancel₀ hk.ne'
    rw [a]; ring
  refine isolate N S f ρ hρ sparse one ?_
  intro z y hy
  have hne : x z ≠ x y := fun h => irr z ((inj h).symm ▸ hy)
  have a := average (f z) (fun s => flag S (f y s)) (flag S) (by
    intro t
    obtain ⟨e,he⟩ := shiftPair _ _ (c z) (c y) hne t
    exact ⟨e,fun s => ⟨(he s).1, congrArg (flag S) (he s).2⟩⟩)
  rw [flag_sum,one,← dens] at a
  apply mul_left_cancel₀ hk.ne'
  rw [a]; ring

def graph (b : ℝ) (a w u : I → ℝ) := b + ∑ i, (a i * u i - w i * (u i)^2)
def gap (w u v : I → ℝ) := ∑ i, w i * (v i - u i)^2
def score (a w u v : I → ℝ) (z : ℝ) := z - ∑ i, (a i - 2*w i*u i)*v i

theorem tangent (b : ℝ) (a w u v : I → ℝ) (z t : ℝ) :
    score a w u u z - score a w u v t =
    gap w u v + (graph b a w v - t) - (graph b a w u - z) := by
  have h : gap w u v = (∑ i, (a i - 2*w i*u i)*v i) -
      (∑ i, (a i - 2*w i*u i)*u i) -
      (∑ i, (a i*v i - w i*(v i)^2)) + (∑ i, (a i*u i - w i*(u i)^2)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  unfold score graph
  rw [h]; ring

/-- Finite tilt followed by strict exposure. The geometric data are allowed to
depend on the sample, but the diagonal quadratic form and positions are fixed. -/
theorem exposed (x : X → I → K) (inj : Function.Injective x) (c : X → K)
    (N : X → Finset X) (irr : ∀ z, z ∉ N z) (S : Finset K)
    (ρ : ℝ) (dens : ρ * Fintype.card K = (S.card : ℝ)) (hρ : 0 ≤ ρ)
    (sparse : ∀ z, (N z).card * ρ ≤ (1:ℝ)/2)
    (u : X → I → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : Sample I K → I → ℝ) (b : Sample I K → ℝ) (z : Sample I K → X → ℤ)
    (far : ∀ i j, i ≠ j → j ∉ N i → ρ ≤ gap w (u i) (u j))
    (below : ∀ s i, (z s i : ℝ) ≤ graph (b s) (a s) w (u i))
    (mark : ∀ s i, residue (x i) (c i) s ∈ S ↔
       graph (b s) (a s) w (u i) - (z s i : ℝ) < ρ) :
    ∃ (s : Sample I K) (G : Finset X), (Fintype.card X : ℝ) * (ρ/2) ≤ G.card ∧
      ∀ i ∈ G, ∀ j, i ≠ j →
        score (a s) w (u i) (u j) (z s j) < score (a s) w (u i) (u i) (z s i) := by
  classical
  obtain ⟨s,hs⟩ := finite_tilt x inj c N irr S ρ dens hρ sparse
  refine ⟨s,_,hs,?_⟩
  intro i hi j hij
  simp only [good, mem_filter, mem_univ, true_and] at hi
  have h := (mark s i).mp hi.1
  rw [← sub_pos, tangent (b s)]
  by_cases hj : j ∈ N i
  · have h2 := not_lt.mp (mt (mark s j).mpr (hi.2 j hj))
    have hn : 0 ≤ gap w (u i) (u j) :=
      sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
    linarith
  · linarith [far i j hij hj, below s j]
end Grid
