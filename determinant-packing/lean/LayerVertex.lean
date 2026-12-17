import Expose
import Prune
import Mathlib.Data.ZMod.Basic
open Delta Matrix Set
noncomputable section
namespace Layers
variable {n r m d : ℕ} {F : Fin r → IV n} {e : Fin r → ℕ} {s : IV n}

/-- The kernel tests in the actual field with two elements. -/
def binaryRank (F : Fin r → IV n) (e : Fin r → ℕ) (s : IV n) (m : ℕ) :=
  ∀ j < m, ∀ u : Fin n → ZMod 2, (∀ i, s i < (2:ℤ)^j → u i = 0) →
    (∀ k, j < e k → (fun i => (F k i : ZMod 2)) ⬝ᵥ u = 0) → u = 0

theorem from_binary (h : binaryRank F e s m) : passes F e s m := by
  intro j hj u support kernel i
  have zero (a : ℤ) : (a : ZMod 2) = 0 ↔ 2 ∣ a := by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd a 2
  have hv := h j hj (fun k => (u k : ZMod 2)) (by
    intro k hk
    simp [support k hk]) (by
      intro k hk
      have eq := (zero _).mpr (kernel k hk)
      simpa [dotProduct] using eq)
  exact (zero _).mp (congrFun hv i)

def price (s : IV n) (m : ℕ) : V n :=
  fun i => ((1+(n:ℤ)*2^m)^(m-level (s i)) : ℤ)

lemma price_eq (t : IV n) :
    price s m ⬝ᵥ castV t = (cost s m t : ℝ) := by
  simp [price,dotProduct,castV,cost]

/-- A finite retained set in the original coordinates, with an affine map
to the slacks. Only the candidate's own slack fiber must be a singleton. -/
theorem retained_vertex (Y : Set (V d)) (fin : Y.Finite) (x : V d) (hx : x ∈ Y)
    (sl : V d → IV n) (hxsl : sl x = s)
    (unique : ∀ y ∈ Y, sl y = s → y = x)
    (A : V d →ₗ[ℝ] V n) (b : V n) (aff : ∀ y ∈ Y, castV (sl y) = A y + b)
    (hp : binaryRank F e s m) (bound : ∀ i, s i < (2:ℤ)^m)
    (synd : ∀ y ∈ Y, same F e s (sl y)) (nn : ∀ y ∈ Y, ∀ i, 0 ≤ sl y i) :
    x ∈ (convexHull ℝ Y).extremePoints ℝ := by
  rw [← Candidates.prune (fin.isCompact_convexHull ℝ) (convex_convexHull ℝ _) fin
    (subset_convexHull ℝ _) extremePoints_convexHull_subset]
  refine ⟨hx,?_⟩
  let f := fun y => price s m ⬝ᵥ A y
  have sub : convexHull ℝ (Y \ {x}) ⊆ {y | f x < f y} := by
    apply convexHull_min
    · rintro y ⟨hy,ne⟩
      have lt := exposure (from_binary hp) (synd y hy) bound (nn y hy)
        (fun eq => ne (unique y hy eq))
      have lt' : price s m ⬝ᵥ castV (sl x) < price s m ⬝ᵥ castV (sl y) := by
        rw [hxsl,price_eq,price_eq]
        exact_mod_cast lt
      rw [aff x hx,aff y hy,dotProduct_add,dotProduct_add] at lt'
      exact lt_of_add_lt_add_right lt'
    intro y hy z hz a c ha hc eq
    change f x < f y at hy
    change f x < f z at hz
    change f x < price s m ⬝ᵥ A (a • y + c • z)
    rw [map_add,map_smul,map_smul,dotProduct_add,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul]
    change f x < a*f y+c*f z
    rcases ha.eq_or_lt with h|h
    · rw [← h,show c = 1 by linarith]
      simpa using hz
    nlinarith [mul_lt_mul_of_pos_left hy h,mul_le_mul_of_nonneg_left hz.le hc,
      congrArg (fun t => t*f x) eq]
  exact fun h => (lt_irrefl (f x)) (sub h)
#print axioms from_binary
#print axioms retained_vertex
end Layers
