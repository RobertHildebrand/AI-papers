import EBox
import EChart
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1800000
variable {J I : Type} [Fintype J] [Fintype I]

def pushGrid (A : I → J → ℤ) (z : I → ℝ) (x : J → ℝ) :=
  fun i => z i + ∑ j, (A i j:ℝ)*x j

def pullDir (A : I → J → ℤ) (r : I → ℝ) :=
  fun j => ∑ i, r i * (A i j:ℝ)

theorem adjoint_grid (A : I → J → ℤ) (z r : I → ℝ) (x : J → ℝ) :
    form r (pushGrid A z x) = form r z + form (pullDir A r) x := by
  change (∑ i, r i*(z i + ∑ j, (A i j:ℝ)*x j)) =
    (∑ i, r i*z i) + ∑ j, (∑ i, r i*(A i j:ℝ))*x j
  simp only [mul_add,sum_add_distrib,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (f:=fun i j => r i*((A i j:ℝ)*x j))]

theorem lattice_box (A : I → J → ℤ) (p : I → ℕ) (q : J → ℕ) (K : ℕ)
    (hp : ∀ i, 0 < p i) (hA : ∀ i j, |A i j| ≤ (K:ℤ) ∧ (A i j ≠ 0 → q j ≤ p i)) :
    ∃ z, ∀ x ∈ rect q, pushGrid A z x ∈ rect (fun i => (2*Fintype.card J*K+1)*p i) := by
  let a := fun i => (Fintype.card J:ℤ)*K*p i
  refine ⟨fun i => (a i:ℝ),?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := (mem_rect _).mp hx
  let v := fun i => ∑ j, A i j*(u j:ℤ)
  have bd (i) : |v i| ≤ a i := by
    apply (abs_sum_le_sum_abs _ _).trans
    have h (j : J) (_ : j ∈ univ) : |A i j*(u j:ℤ)| ≤ (K:ℤ)*p i := by
      by_cases e : A i j = 0
      · rw [e,zero_mul,abs_zero];positivity
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg (u j))]
      exact mul_le_mul (hA i j).1 (by exact_mod_cast (hu j).le.trans ((hA i j).2 e))
        (by positivity) (by positivity)
    apply (sum_le_sum h).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    unfold a
    exact le_of_eq (by ring)
  have pos (i) : 0 ≤ a i + v i := by linarith [(abs_le.mp (bd i)).1]
  refine (mem_rect _).mpr ⟨fun i => (a i + v i).toNat,?_,?_⟩
  · intro i
    have h : a i + v i < (2*(Fintype.card J:ℤ)*K+1)*p i := by
      have ub := (abs_le.mp (bd i)).2
      have hpi : 0 < (p i:ℤ) := by exact_mod_cast hp i
      unfold a at *
      nlinarith
    rw [← Int.ofNat_lt,Int.toNat_of_nonneg (pos i)]
    push_cast
    exact h
  ext i
  change (((a i + v i).toNat:ℕ):ℝ) = _
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (pos i)]
  simp [v,pushGrid,emb]

theorem matrix_transfer (A : I → J → ℤ) (p : I → ℕ) (q : J → ℕ) (K : ℕ)
    (hp : ∀ i, 0 < p i) (hA : ∀ i j, |A i j| ≤ (K:ℤ) ∧ (A i j ≠ 0 → q j ≤ p i))
    (D : Set (J → ℝ)) (U : Set (I → ℝ))
    (dual : ∀ t ∈ intrinsicInterior ℝ D, ∃ r ∈ intrinsicInterior ℝ U,
      ∃ a : ℝ, 0 < a ∧ pullDir A r = a • t) :
    cap D (rect q) ≤ cap U (rect p) * (2*Fintype.card J*K+1)^Fintype.card I := by
  obtain ⟨z,sub⟩ := lattice_box A p q K hp hA
  apply le_trans _ (enlarge U p (fun i => (2*Fintype.card J*K+1)*p i) _ hp (fun _ => le_rfl))
  apply transport D U _ _ (pushGrid A z) sub
  intro t ht
  obtain ⟨r,hr,a,ha,eq⟩ := dual t ht
  refine ⟨r,hr,?_⟩
  intro x _ y _ lt
  rw [adjoint_grid,adjoint_grid,eq,swap_form (a • t) y,swap_form (a • t) x,map_smul,map_smul,
    swap_form y t,swap_form x t]
  exact add_lt_add_right (mul_lt_mul_of_pos_left lt ha) _
end Sector
