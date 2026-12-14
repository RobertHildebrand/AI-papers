import Mathlib
namespace JointCuts

/-- An equalizing transfer between two sorted coordinates increases their product. -/
theorem equalizing_transfer_product (a b t : ℝ) (ht : 0 ≤ t)
    (hmax : t ≤ (b-a)/2) : a*b ≤ (a+t)*(b-t) := by
  have hnon : 0 ≤ t*(b-a-t) := mul_nonneg ht (by linarith)
  nlinarith

/-- Equality in an equalizing transfer forces a zero transfer. -/
theorem equalizing_transfer_equality (a b t : ℝ) (ht : 0 ≤ t)
    (hmax : t ≤ (b-a)/2) : (a+t)*(b-t)=a*b ↔ t=0 := by
  constructor
  · intro heq
    by_contra hne
    have hp : 0<t := lt_of_le_of_ne ht (Ne.symm hne)
    have hprod : 0 < t*(b-a-t) := mul_pos hp (by linarith)
    nlinarith
  · intro h; subst t; ring

/-- The sorted-prefix product lemma and its equality case in dimension two. -/
theorem two_coordinate_majorization (a₁ a₂ b₁ b₂ : ℝ)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hp : b₁ ≤ a₁)
    (hsum : a₁+a₂=b₁+b₂) :
    b₁*b₂ ≤ a₁*a₂ ∧ (a₁*a₂=b₁*b₂ ↔ a₁=b₁ ∧ a₂=b₂) := by
  have ht : 0 ≤ a₁-b₁ := by linarith
  have hmax : a₁-b₁ ≤ (b₂-b₁)/2 := by linarith
  have hprod := equalizing_transfer_product b₁ b₂ (a₁-b₁) ht hmax
  have heq := equalizing_transfer_equality b₁ b₂ (a₁-b₁) ht hmax
  have he1 : b₁+(a₁-b₁)=a₁ := by ring
  have he2 : b₂-(a₁-b₁)=a₂ := by linarith
  rw [he1, he2] at hprod heq
  refine ⟨hprod, ?_⟩
  constructor
  · intro h
    have ht0 := heq.mp h
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩; rfl

#print axioms two_coordinate_majorization
end JointCuts
