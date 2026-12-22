import BAnchor
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem cloud_census (A S : Finset (J → ℤ)) (T : ℕ) (hd : 0 < Fintype.card J)
    (stop : Set.InjOn (red (4*mesh J*2^T)) (S : Set (J → ℤ)))
    (mid : ∀ x ∈ S, (1/2:ℝ) • vec x ∈ cloud A) :
    S.card ≤ 2^(∑ j ∈ range T, rank (dirs A) j) * (4*mesh J)^Fintype.card J := by
  apply census _ _ _ _ (by unfold mesh;positivity) stop
  intro k x hx y hy z eq
  refine ⟨_,mid x hx,_,mid y hy,?_⟩
  ext i
  have he : (x i:ℝ) - (y i:ℝ) = (4*(mesh J:ℝ)*2^k)*(z i:ℝ) := by exact_mod_cast eq i
  simp only [Pi.smul_apply,Pi.sub_apply,vec,smul_eq_mul]
  rw [pow_succ]
  linear_combination -he/2
end Body
