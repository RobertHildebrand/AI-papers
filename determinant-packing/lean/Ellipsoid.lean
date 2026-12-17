import Residue
import Mathlib.LinearAlgebra.Matrix.PosDef
open Delta Matrix Set
noncomputable section
namespace Residue
variable {n : ℕ} {Q : Sq n} {c : V n} {R : ℝ} {x : IV n}

def quad (Q : Sq n) (v : V n) := v ⬝ᵥ (Q *ᵥ v)
def ellipsoid (Q : Sq n) (c : V n) (R : ℝ) := {y | quad Q (y-c) ≤ R^2}

lemma expand (h : Q.IsHermitian) (v u : V n) (a : ℝ) :
    quad Q (v+a • u) = quad Q v + 2*a*(v ⬝ᵥ Q *ᵥ u) + a^2*quad Q u := by
  have tr : Qᵀ = Q := by
    ext i j
    simpa using congrArg (fun M : Sq n => M i j) h.eq
  have cross : u ⬝ᵥ Q *ᵥ v = v ⬝ᵥ Q *ᵥ u := by
    rw [dotProduct_mulVec,← mulVec_transpose,tr,dotProduct_comm]
  unfold quad
  simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,cross]
  ring

/-- Exact criterion for a symmetric step, including the boundary. -/
theorem symmetric_step (h : Q.IsHermitian) (v u : V n) :
    (quad Q (v+u) ≤ R^2 ∧ quad Q (v-u) ≤ R^2) ↔
      quad Q u + 2*|v ⬝ᵥ Q *ᵥ u| ≤ R^2 - quad Q v := by
  have p := expand h v u 1
  have m := expand h v u (-1)
  rw [one_smul] at p
  rw [neg_one_smul,← sub_eq_add_neg] at m
  rw [p,m]
  rcases le_total 0 (v ⬝ᵥ Q *ᵥ u) with a|a
  · rw [abs_of_nonneg a]
    constructor
    · rintro ⟨hp,_⟩; linarith
    · intro; constructor <;> linarith
  · rw [abs_of_nonpos a]
    constructor
    · rintro ⟨_,hm⟩; linarith
    · intro; constructor <;> linarith

theorem parity_max (h : Q.PosSemidef) (hx : irreducible (ellipsoid Q c R) x)
    {y : V n} (hy : y ∈ part (ellipsoid Q c R) x 2) (ne : y ≠ castV x) :
    (castV x-c) ⬝ᵥ Q *ᵥ y < (castV x-c) ⬝ᵥ Q *ᵥ castV x := by
  obtain ⟨hy,u,rfl⟩ := hy
  push_cast at *
  let v := castV x-c
  let w := castV u
  have q0 : 0 ≤ quad Q w := by simpa [quad] using h.dotProduct_mulVec_nonneg w
  have qx : quad Q v ≤ R^2 := hx.1
  have qy : quad Q (v+(2:ℝ) • w) ≤ R^2 := by
    change quad Q (castV x+(2:ℝ) • castV u-c) ≤ R^2 at hy
    rwa [add_sub_right_comm] at hy
  rw [expand h.1] at qy
  by_contra! bad
  rw [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul] at bad
  have pos : 0 ≤ v ⬝ᵥ Q *ᵥ w := by
    change v ⬝ᵥ Q *ᵥ castV x ≤ v ⬝ᵥ Q *ᵥ castV x + 2*(v ⬝ᵥ Q *ᵥ w) at bad
    linarith
  have both := (symmetric_step (R := R) h.1 v w).mpr (by rw [abs_of_nonneg pos]; linarith)
  have hu : u = 0 := hx.2 u
    (by change quad Q (castV x+castV u-c) ≤ R^2; rw [add_sub_right_comm]; exact both.1)
    (by change quad Q (castV x-castV u-c) ≤ R^2; rw [sub_right_comm]; exact both.2)
  apply ne
  rw [hu]
  ext
  simp [castV]

#print axioms symmetric_step
#print axioms parity_max
end Residue
