import Lift
open Finset
noncomputable section
namespace Grid
variable {J X : Type} [Fintype J] [Fintype X]

def strict (u : X → J → ℕ) := ∀ x, ∃ a, ∀ y, x ≠ y → value a (u y) < value a (u x)

/-- Full-dimensional enclosing-box form of Andrews. The designated exposed
points lie in a set containing a translate of the coordinate simplex. -/
def Andrews (d : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (J : Type) [Fintype J] [DecidableEq J], Fintype.card J ≤ d →
    ∀ (q : J → ℕ) (A : Set (J → ℕ)), (∀ y ∈ A, ∀ i, y i ≤ q i) →
    (∃ x ∈ A, ∀ i, (fun j => x j + if j = i then 1 else 0) ∈ A) →
    ∀ (X : Type) [Fintype X] (u : X → J → ℕ), Function.Injective u →
    (∀ x, u x ∈ A) → (∀ x, ∃ a, ∀ y ∈ A, u x ≠ y → value a y < value a (u x)) →
    (Fintype.card X:ℝ) ≤ C * (∏ i, (q i:ℝ)) /
        ((∏ i, (q i:ℝ)) ^ (((Fintype.card J+1 : ℕ):ℝ)⁻¹))^2

theorem box_andrews {d : ℕ} {C : ℝ} (ha : Andrews d C) (hj : Fintype.card J ≤ d)
    (q : J → ℕ) (u : X → J → ℕ) (bd : ∀ x i, u x i < q i) (sep : strict u) :
    (Fintype.card X:ℝ) ≤ C * (∏ i, (q i:ℝ)) /
        ((∏ i, (q i:ℝ)) ^ (((Fintype.card J+1 : ℕ):ℝ)⁻¹))^2 := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
    rw [Fintype.card_eq_zero,Nat.cast_zero]
    have := ha.1
    positivity
  | inr h =>
    choose a hh using sep
    choose b hn hb using fun x => perturb u x (a x) (hh x)
    let t := fun x i => if 0 < b x i then 1 else (0:ℕ)
    let A : Set (J → ℕ) := {z | ∃ x, ∀ i, u x i ≤ z i ∧ z i ≤ u x i + 1}
    let v := fun x i => u x i + t x i
    have hv (x : X) : v x ∈ A := by
      refine ⟨x,fun i => ?_⟩
      unfold v t; split <;> omega
    have add (x y : X) : value (b x) (v y) = value (b x) (u y) + value (b x) (t y) := by
      simp [v,value,mul_add,sum_add_distrib]
    have mx (x y : X) (z : J → ℕ) (hz : ∀ i, u y i ≤ z i ∧ z i ≤ u y i + 1) :
        value (b x) z ≤ value (b x) (u y) + value (b x) (t x) ∧
        (value (b x) (u y) + value (b x) (t x) ≤ value (b x) z →
           ∀ i, z i = u y i + t x i) := by
      unfold value
      rw [← sum_add_distrib]
      have step (i : J) : b x i * (z i:ℝ) ≤ b x i * u y i + b x i * t x i ∧
          (z i ≠ u y i + t x i → b x i * (z i:ℝ) < b x i * u y i + b x i * t x i) := by
        have hi := hz i
        have h1 : z i = u y i ∨ z i = u y i + 1 := by omega
        rcases lt_or_gt_of_ne (hn x i) with h|h
        · rcases h1 with e|e <;> simp [t,not_lt.mpr h.le,e]; (constructor <;> linarith)
        · rcases h1 with e|e <;> simp [t,h,e] <;> linarith
      refine ⟨sum_le_sum fun i _ => (step i).1,?_⟩
      intro he i
      by_contra hne
      exact not_lt.mpr he (sum_lt_sum (fun j _ => (step j).1) ⟨i,mem_univ _,(step i).2 hne⟩)
    have winner (x y : X) (he : value (b x) (v x) ≤ value (b x) (v y)) : x = y := by
      by_contra hne
      rw [add] at he
      linarith [(mx x y (v y) (fun i => by unfold v t; split <;> omega)).1,hb x y hne]
    refine ha.2 J hj q A ?_ ?_ X v (fun x y h => winner x y (by rw [h])) hv ?_
    · rintro z ⟨x,hz⟩ i
      exact (hz i).2.trans (bd x i)
    · obtain ⟨x⟩ := h
      refine ⟨u x,⟨x,fun i => by simp⟩,fun i => ⟨x,fun j => ?_⟩⟩
      by_cases hh : j = i <;> simp [hh]
    · refine fun x => ⟨b x,?_⟩
      rintro z ⟨y,hz⟩ ne
      rw [add]
      by_cases eq : x = y
      · subst y
        exact lt_of_not_ge fun bad => ne (funext ((mx x x z hz).2 bad)).symm
      · exact (mx x y z hz).1.trans_lt (add_lt_add_left (hb x y eq) _)
end Grid
