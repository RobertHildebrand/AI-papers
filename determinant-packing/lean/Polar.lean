import Local
import Mathlib.Analysis.Convex.Hull
open Matrix Set Delta
noncomputable section
namespace Radial
variable {n m : ℕ} {A : Fin m → IV n} {b : IV m} {x : IV n}

def body (A : Fin m → IV n) (b : IV m) (x : IV n) :=
  convexHull ℝ (insert (0 : V n) (range (nr A b x)))

theorem translated (hx : feasible A b x) (y u : V n)
    (hy : ∀ i, realRows A i ⬝ᵥ y ≤ b i)
    (hu : ∀ i, realRows A i ⬝ᵥ u ≤ 1) :
    ∀ l ∈ body A b x, l ⬝ᵥ (y - castV x + u) ≤ 1 := by
  let v := y - castV x + u
  have cv : Convex ℝ {l : V n | l ⬝ᵥ v ≤ 1} := by
    intro a ha d hd s t hs ht hst
    change a ⬝ᵥ v ≤ 1 at ha
    change d ⬝ᵥ v ≤ 1 at hd
    change (s • a + t • d) ⬝ᵥ v ≤ 1
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left ha hs,mul_le_mul_of_nonneg_left hd ht]
  suffices h : body A b x ⊆ {l : V n | l ⬝ᵥ v ≤ 1} from fun _ hl => h hl
  apply convexHull_min _ cv
  rintro l (rfl|⟨i,rfl⟩)
  · simp
  change nr A b x i ⬝ᵥ (y - castV x + u) ≤ 1
  rw [nr,smul_dotProduct,smul_eq_mul,inv_mul_le_iff₀ (by linarith [sn hx i]),
    dotProduct_add,dotProduct_sub]
  have he : realRows A i ⬝ᵥ castV x = (↑(A i ⬝ᵥ x) : ℝ) := castdot _ _
  unfold slack
  rw [Int.cast_sub,he]
  linarith [hy i,hu i]

/-- The translated center in the polar, including an arbitrary half-body shift. -/
theorem shifted_center (hx : feasible A b x) (y u c d v : V n) (z h : ℝ)
    (hy : ∀ i, realRows A i ⬝ᵥ y ≤ b i)
    (hu : ∀ i, realRows A i ⬝ᵥ u ≤ 1)
    (plus : c+d ∈ body A b x) (minus : c-d ∈ body A b x)
    (polar : ∀ l ∈ body A b x, |l ⬝ᵥ v| ≤ 1)
    (height : z ≤ 1-c ⬝ᵥ u+c ⬝ᵥ y-h) :
    |d ⬝ᵥ (y-castV x+u+(1/2:ℝ) • v)| ≤
      3/2-c ⬝ᵥ u+(1-c ⬝ᵥ u+c ⬝ᵥ castV x-h)-z := by
  have p := translated hx y u hy hu _ plus
  have q := translated hx y u hy hu _ minus
  have a := abs_le.mp (polar _ plus)
  have e := abs_le.mp (polar _ minus)
  rw [add_dotProduct] at a p
  rw [sub_dotProduct] at e q
  rw [dotProduct_add,dotProduct_sub] at p q
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,abs_le]
  constructor <;> linarith
#print axioms translated
#print axioms shifted_center
end Radial
