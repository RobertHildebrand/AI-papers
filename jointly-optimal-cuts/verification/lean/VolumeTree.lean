import Shear

namespace JointCuts
variable {k d : ℕ}

/-- At a branch, cut the orthant along zᵢ = r zⱼ. At a leaf give
the index of a componentwise least row. -/
inductive VolumeTree (k d : ℕ) where
  | leaf (t : Fin k)
  | branch (i j : Fin d) (r : ℚ) (left right : VolumeTree k d)

def moveRow (A : Fin k → Fin d → ℚ) (i j : Fin d) (r : ℚ) :=
  fun t l => if l = j then A t l + r * A t i else A t l

def VolumeTree.eval : VolumeTree k d → (Fin k → Fin d → ℚ) → Option ℚ
  | .leaf i, A =>
    if ∀ t j, A i j ≤ A t j then some (1 / (d.factorial * (List.ofFn (A i)).prod)) else none
  | .branch i j r l h, A =>
    if i ≠ j ∧ 0 < r then
      Option.map₂ (· + ·) (l.eval (moveRow A i j r)) (h.eval (moveRow A j i r⁻¹))
    else none

noncomputable def realRows (A : Fin k → Fin d → ℚ) : Fin k → Fin d → ℝ :=
  fun t j => A t j

theorem moveRow_real (A : Fin k → Fin d → ℚ) (i j : Fin d) (r : ℚ) :
    realRows (moveRow A i j r) = shearRows (realRows A) i j r := by
  funext t u
  by_cases he : u = j <;> simp [realRows,moveRow,shearRows,he]

theorem moveRow_pos (A : Fin k → Fin d → ℚ) (hp : ∀ t j, 0 < A t j)
    (i j : Fin d) (r : ℚ) (hr : 0 < r) : ∀ t u, 0 < moveRow A i j r t u := by
  intro t u
  unfold moveRow
  split
  · exact add_pos (hp _ _) (mul_pos hr (hp _ _))
  · exact hp _ _

/-- Only the tree and input are supplied. Success proves an exact Lebesgue volume. -/
theorem VolumeTree.sound (T : VolumeTree k d) (A : Fin k → Fin d → ℚ)
    (hp : ∀ t j, 0 < A t j) (v : ℚ) (he : T.eval A = some v) :
    unionScore (realRows A) = (v : ℝ) := by
  induction T generalizing A v with
  | leaf i =>
    rw [VolumeTree.eval] at he
    split at he
    next hm =>
      injection he with h
      rw [← h, least_row_score (realRows A) i
        (fun j => Rat.cast_pos.mpr (hp i j)) (fun t j => Rat.cast_le.mpr (hm t j))]
      simp [Fin.prod_ofFn, realRows]
    next => contradiction
  | branch i j r l h il ih =>
    rw [VolumeTree.eval] at he
    split at he
    next hr =>
      cases hl : l.eval (moveRow A i j r) with
      | none => simp [hl] at he
      | some a =>
        cases hh : h.eval (moveRow A j i r⁻¹) with
        | none => simp [hl,hh] at he
        | some b =>
          have eq : a+b = v := by simpa [hl,hh] using he
          have u := il _ (moveRow_pos A hp i j r hr.2) a hl
          have w := ih _ (moveRow_pos A hp j i r⁻¹ (inv_pos.mpr hr.2)) b hh
          rw [moveRow_real] at u
          rw [moveRow_real,Rat.cast_inv] at w
          rw [shear_split (realRows A) (fun t j => Rat.cast_pos.mpr (hp t j)) i j hr.1
            (r : ℝ) (Rat.cast_pos.mpr hr.2),u,w,← eq,Rat.cast_add]
    next => contradiction

end JointCuts
