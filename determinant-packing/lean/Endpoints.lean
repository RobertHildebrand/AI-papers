import LinearDelta
open Set Matrix
noncomputable section
namespace Delta
variable {m n : ℕ}

def realFeasible (A : Fin m → IV n) (b : V m) (x : IV n) :=
  ∀ i, realRows A i ⬝ᵥ castV x ≤ b i

theorem round_rhs (A : Fin m → IV n) (b : V m) :
    realFeasible A b = feasible A (fun i => ⌊b i⌋) := by
  funext x
  simp only [realFeasible,realRows,castdot,feasible,Int.le_floor]

theorem real_delta (A : Fin m → IV n) (b : V m) (D : ℝ)
    (rank : ∃ f, (rows (realRows A) f).det ≠ 0)
    (bound : ∀ f, |(rows (realRows A) f).det| ≤ D) :
    let E := (convexHull ℝ (castV '' {x | realFeasible A b x})).extremePoints ℝ
    E.Finite ∧ (E.ncard : ℝ) ≤ factor n * D := by
  rw [round_rhs]
  obtain ⟨_,fin,h,h'⟩ := linear_delta A (fun i => ⌊b i⌋) D rank bound
  exact ⟨fin,(Nat.cast_le.mpr h).trans h'⟩

variable {A : Fin m → IV 1} {b : IV m}
lemma between {x y z : IV 1} (hx : feasible A b x) (hy : feasible A b y)
    (l : x 0 ≤ z 0) (r : z 0 ≤ y 0) : feasible A b z := by
  intro i
  have p := hx i
  have q := hy i
  simp only [dotProduct,Fin.sum_univ_one] at p q ⊢
  rcases le_total 0 (A i 0) with h|h
  · exact (mul_le_mul_of_nonneg_left r h).trans q
  · exact (mul_le_mul_of_nonpos_left l h).trans p

theorem endpoints (A : Fin m → IV 1) (b : IV m) :
    {x | irred A b x}.Finite ∧ (vertices A b).Finite ∧
    (vertices A b).ncard ≤ {x | irred A b x}.ncard ∧
    {x | irred A b x}.ncard ≤ 2 := by
  classical
  let S := {x | irred A b x}
  let e : IV 1 := fun _ => 1
  have ne : e ≠ 0 := fun h => by simpa [e] using congrFun h 0
  let f : IV 1 → Bool := fun x => decide (feasible A b (x+e))
  have sep (x y : IV 1) (hx : x ∈ S) (hy : y ∈ S) (lt : x 0 < y 0) : f x ≠ f y := by
    have p : feasible A b (x+e) := between hx.1 hy.1 (by simp [e]) (by simp [e]; omega)
    have q : feasible A b (y-e) := between hx.1 hy.1 (by simp [e]; omega) (by simp [e])
    have r : ¬feasible A b (y+e) := fun h => ne (hy.2 e h q)
    simp [f,p,r]
  have inj : S.InjOn f := by
    intro x hx y hy eq
    rcases lt_trichotomy (x 0) (y 0) with h|h|h
    · exact (sep x y hx hy h eq).elim
    · ext i
      fin_cases i
      exact h
    · exact (sep y x hy hx h eq.symm).elim
  have hs : S.Finite := (Set.finite_univ (α := Bool)).of_injOn (mapsTo_univ _ _) inj
  let : Finite ↥S := hs
  have hv : vertices A b ⊆ castV '' S := extreme_irred
  refine ⟨hs,(hs.image _).subset hv,(ncard_le_ncard hv (hs.image _)).trans ncard_image_le,?_⟩
  change S.ncard ≤ 2
  rw [← inj.ncard_image]
  simpa using ncard_le_ncard (subset_univ (f '' S))

#print axioms round_rhs
#print axioms real_delta
#print axioms endpoints
end Delta
