import Minkowski.Signing
namespace Minkowski
open Matrix
/- An integer array indexed by α × β. Rows below read the grand total,
one row sum, or one column sum, respectively. -/
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def margins (α β : Type*) [DecidableEq α] [DecidableEq β] :
    Matrix (Option (Sum α β)) (α × β) ℤ :=
  Matrix.of fun r p => match r with
  | none => 1
  | some (.inl i) => if i = p.1 then 1 else 0
  | some (.inr j) => if j = p.2 then 1 else 0

def factor (t : ℤ) : Option (Sum α β) → ℤ
| none => 1
| some (.inl _) => if t = 0 then 1 else -1
| some (.inr _) => -1

private theorem select {ρ : Type*} [DecidableEq ρ] {n : ℕ} (f : Fin n → ρ)
    (inj : Function.Injective f) (c : Fin n → ℤ) (bd : ∀ i, |c i| ≤ 1) (q : ρ) :
    (∑ i, if f i = q then |c i| else 0) = 0 ∨
    (∑ i, if f i = q then |c i| else 0) = 1 := by
  by_cases h : ∃ i, f i = q
  · obtain ⟨i,rfl⟩ := h
    simp only [inj.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have := abs_nonneg (c i)
    have := bd i
    omega
  · push Not at h
    left; simp [h]

theorem margins_tu : (margins α β).IsTotallyUnimodular := by
  apply CanSign.tu
  intro n f hf c hc
  let val (q : Option (Sum α β)) := ∑ i, if f i = q then |c i| else 0
  let t := val none
  let w (i) := factor t (f i) * |c i|
  refine ⟨w,?_,?_⟩
  · intro i
    unfold w
    rcases f i with _|a
    · simp [factor]
    rcases a with i|j
    · by_cases h : t = 0 <;> simp [factor,h]
    · simp [factor]
  · rintro ⟨a,b⟩
    let L : Option (Sum α β) := some (.inl a)
    let R : Option (Sum α β) := some (.inr b)
    have e (i) : w i * margins α β (f i) (a,b) =
        (if f i = none then |c i| else 0) +
        (if t = 0 then 1 else -1) * (if f i = L then |c i| else 0) -
        (if f i = R then |c i| else 0) := by
      unfold w
      rcases f i with _|s
      · simp [margins,L,R,factor]
      rcases s with u|v
      · by_cases h : u = a <;> simp [margins,L,R,factor,h]
      · by_cases h : v = b <;> simp [margins,L,R,factor,h]
    simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    change |t + (if t = 0 then 1 else -1) * val L - val R| ≤ 1
    have T : t = 0 ∨ t = 1 := select f hf c hc none
    have A : val L = 0 ∨ val L = 1 := select f hf c hc L
    have B : val R = 0 ∨ val R = 1 := select f hf c hc R
    rw [abs_le]
    split <;> simp only [one_mul,neg_mul] <;> omega

/-- E_r([I_d; 1ᵀ]) in the row order entries, total, row sums, column sums.
The two index types have cardinalities r and d. -/
def arrayExtension (α β : Type*) [DecidableEq α] [DecidableEq β] :=
  Matrix.fromRows (1 : Matrix (α × β) (α × β) ℤ) (margins α β)

theorem arrayExtension_tu : (arrayExtension α β).IsTotallyUnimodular :=
  (Matrix.one_fromRows_isTotallyUnimodular_iff _).mpr margins_tu
end Minkowski
