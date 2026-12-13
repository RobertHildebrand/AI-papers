import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Matrix
namespace Slices
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def gram (a : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => inner ℝ (a i) (a j)

noncomputable def covol (a : Fin n → E) : ℝ := Real.sqrt (gram a).det

theorem slice (a : Fin (n+1) → E) (v : E) (x : Fin (n+1) → ℝ)
    (hx : ∑ i, x i • a i = v)
    (h : ∀ i, inner ℝ (a i) v = (Pi.single 0 1 : Fin (n+1) → ℝ) i) :
    covol (fun i : Fin n => a i.succ) = ‖v‖ * covol a := by
  have he : (gram a).mulVec x = Pi.single 0 1 := by
    funext i
    rw [← h i, ← hx, inner_sum]
    simp [Matrix.mulVec, dotProduct, gram, real_inner_smul_right, mul_comm]
  have hv : ‖v‖ ^ 2 = x 0 := by
    calc
      _ = inner ℝ (∑ i, x i • a i) v := by rw [hx, real_inner_self_eq_norm_sq]
      _ = x 0 := by simp [sum_inner, real_inner_smul_left, h, Pi.single_apply]
  have eq := congrArg (fun u => ((gram a).adjugate.mulVec u) 0) he
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_single] at eq
  have hc : (gram a).det * x 0 = (gram a).adjugate 0 0 := by
    simpa [Matrix.col] using eq
  rw [adjugate_fin_succ_eq_det_submatrix] at hc
  simp at hc
  have hd : (gram (fun i : Fin n => a i.succ)).det = ‖v‖^2 * (gram a).det := by
    rw [hv, mul_comm]
    exact hc.symm
  unfold covol
  rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

#print axioms slice

theorem width {K : Set E} {v p : E} {η W : ℝ} (hη : 0 < η)
    (hv : v ≠ 0)
    (ball : ∀ t : ℝ, ‖t • v‖ ≤ η → p + t • v ∈ K)
    (hw : ∀ a ∈ K, ∀ b ∈ K, inner ℝ (a-b) v ≤ W) :
    ‖v‖ ≤ W / (2*η) := by
  have hn := norm_pos_iff.mpr hv
  let u := (η / ‖v‖) • v
  have hu : ‖u‖ = η := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hη hn),
      div_mul_cancel₀ _ hn.ne']
  have e := hw _ (ball _ hu.le) _ (ball (-(η / ‖v‖)) (by rw [neg_smul, norm_neg, hu]))
  rw [neg_smul, inner_sub_left, inner_add_left, inner_add_left, inner_neg_left] at e
  have f : inner ℝ u v = η * ‖v‖ := by
    unfold u
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [f] at e
  apply (le_div_iff₀ (by linarith : 0 < 2*η)).mpr
  linarith

theorem chain (D : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C) (root : D 0 = 1)
    (step : ∀ i < n, D (i+1) ≤ C * D i) : D n ≤ C ^ n := by
  induction n with
  | zero => simp [root]
  | succ k ih =>
    rw [pow_succ']
    exact (step k (Nat.lt_succ_self k)).trans
      (mul_le_mul_of_nonneg_left (ih fun i hi => step i (Nat.lt_succ_of_lt hi)) hc)

#print axioms width
#print axioms chain

/-- Witnesses at a single branching node. Only a diameter parallel to v is needed. -/
structure Step (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η W parent child : ℝ) where
  k : ℕ
  a : Fin (k+1) → E
  v : E
  x : Fin (k+1) → ℝ
  combo : ∑ i, x i • a i = v
  dual : ∀ i, inner ℝ (a i) v = (Pi.single 0 1 : Fin (k+1) → ℝ) i
  before : parent = covol a
  after : child = covol (fun i : Fin k => a i.succ)
  K : Set E
  p : E
  segment : ∀ t : ℝ, ‖t • v‖ ≤ η → p + t • v ∈ K
  narrow : ∀ y ∈ K, ∀ z ∈ K, inner ℝ (y-z) v ≤ W

theorem growth (D : ℕ → ℝ) {η W : ℝ} (hη : 0 < η) (hW : 0 ≤ W)
    (root : D 0 = 1) (steps : ∀ i < n, Step E η W (D i) (D (i+1))) :
    D n ≤ (W / (2*η)) ^ n := by
  apply chain D _ (div_nonneg hW (by linarith)) root
  intro i hi
  let s := steps i hi
  have hv : s.v ≠ 0 := by
    intro h
    have hh := s.dual 0
    simp [h] at hh
  conv => rhs; rw [s.before]
  conv => lhs; rw [s.after]
  rw [slice s.a s.v s.x s.combo s.dual]
  exact mul_le_mul_of_nonneg_right (width hη hv s.segment s.narrow) (Real.sqrt_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem column (a : Fin n → E) {D B J : ℝ}
    (unit : ∀ i, 1 ≤ ‖a i‖) (reduced : ∏ i, ‖a i‖ ≤ B * D)
    (hB : 0 ≤ B) (bound : D ≤ J) (i : Fin n) : ‖a i‖ ≤ B * J := by
  have h : ‖a i‖ ≤ ∏ j, ‖a j‖ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod fun j _ => unit j)
  exact h.trans (reduced.trans (mul_le_mul_of_nonneg_left bound hB))

theorem representative (a : Fin n → E) (t : Fin n → ℝ) {p : E} {S J : ℝ}
    (hp : ‖p‖ ≤ S) (ht : ∀ i, |t i| ≤ 1) (ha : ∀ i, ‖a i‖ ≤ J) :
    ‖p + ∑ i, t i • a i‖ ≤ S + n * J := by
  apply (norm_add_le _ _).trans
  apply add_le_add hp
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, J := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ht i)).trans (ha i)
    _ = _ := by simp

theorem label {x z v : E} {S J C : ℝ} {j : ℤ}
    (hx : ‖x‖ ≤ S) (hz : ‖z‖ ≤ S + n * J) (hv : ‖v‖ ≤ C)
    (hj : inner ℝ (x-z) v = (j : ℝ)) : |(j : ℝ)| ≤ C * (2*S + n*J) := by
  rw [← hj, mul_comm C]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ((norm_sub_le x z).trans (by linarith)) hv (norm_nonneg _)
      (by linarith [norm_nonneg x, norm_nonneg z]))

#print axioms growth
#print axioms column
#print axioms representative
#print axioms label

/-- The kernel and a unit lift split the lattice as an additive group. -/
def split {L : Type*} [AddCommGroup L] (f : L →+ ℤ) (d : L) (hd : f d = 1) :
    L ≃+ (f.ker × ℤ) where
  toFun y := (⟨y - f y • d, by simp [AddMonoidHom.mem_ker, hd]⟩, f y)
  invFun u := u.1.val + u.2 • d
  left_inv y := sub_add_cancel _ _
  right_inv := by
    rintro ⟨⟨y, hy⟩, j⟩
    change f y = 0 at hy
    apply Prod.ext
    · apply Subtype.ext
      simp [hy, hd]
    · simp [hy, hd]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change x + y - f (x+y) • d = (x - f x • d) + (y - f y • d)
      rw [map_add, add_smul, add_sub_add_comm]
    · simp
#print axioms split
end Slices
