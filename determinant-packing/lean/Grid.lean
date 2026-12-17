import Base
open Delta Finset
namespace Grid
variable {d : ℕ}
abbrev Term (d : ℕ) := Fin d ⊕ (Fin d × Fin d)

/-- The coordinate terms have weight two and each ordered pair has weight
one. Thus the quadratic is twice the paper's quadratic. -/
def mult : Term d → ℤ
  | .inl _ => 2
  | .inr _ => 1

def form (z : IV d) : Term d → ℤ
  | .inl i => z i
  | .inr (i,j) => z i - z j

def offset (σ : Equiv.Perm (Fin d)) : Term d → ℤ
  | .inl _ => 0
  | .inr (i,j) => if σ j < σ i then -1 else 0

def base (p : IV d) (σ : Equiv.Perm (Fin d)) (a : Term d) :=
  form p a + offset σ a

def quad (z : IV d) := ∑ a : Term d, mult a * (form z a)^2
def plane (p : IV d) (σ : Equiv.Perm (Fin d)) (z : IV d) :=
  ∑ a : Term d, mult a * ((2*base p σ a+1)*form z a-base p σ a*(base p σ a+1))

lemma gap (h w : ℤ) : 0 ≤ w^2 - ((2*h+1)*w-h*(h+1)) ∧
    (w^2 - ((2*h+1)*w-h*(h+1)) = 0 ↔ w = h ∨ w = h+1) := by
  rw [show w^2 - ((2*h+1)*w-h*(h+1)) = (w-h)*(w-h-1) by ring]
  constructor
  · by_cases h' : w ≤ h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  rw [mul_eq_zero]
  omega

lemma mult_pos (a : Term d) : 0 < mult a := by cases a <;> simp [mult]

theorem support (p z : IV d) (σ : Equiv.Perm (Fin d)) :
    plane p σ z ≤ quad z ∧
    (plane p σ z = quad z ↔ ∀ a, form z a = base p σ a ∨ form z a = base p σ a + 1) := by
  let f := fun a => mult a * ((form z a)^2 -
    ((2*base p σ a+1)*form z a-base p σ a*(base p σ a+1)))
  have h (a : Term d) (_ : a ∈ univ) : 0 ≤ f a :=
    mul_nonneg (mult_pos a).le (gap _ _).1
  have eq : quad z - plane p σ z = ∑ a, f a := by
    unfold quad plane f
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm
  rw [← sub_nonneg,eq,eq_comm (a := plane p σ z),← sub_eq_zero,eq]
  refine ⟨sum_nonneg h,?_⟩
  rw [sum_eq_zero_iff_of_nonneg h]
  simp only [mem_univ,forall_const,f,mul_eq_zero,(mult_pos _).ne',false_or,(gap _ _).2]

def chain (p : IV d) (σ : Equiv.Perm (Fin d)) (k : ℕ) : IV d :=
  fun i => p i + if (σ i).val < k then 1 else 0

theorem tight (p z : IV d) (σ : Equiv.Perm (Fin d)) :
    plane p σ z = quad z ↔ ∃ k ≤ d, z = chain p σ k := by
  rw [(support p z σ).2]
  constructor
  · intro h
    have bit (i : Fin d) : z i = p i ∨ z i = p i+1 := by
      simpa [form,base,offset] using h (.inl i)
    have mono (i j : Fin d) (lt : (σ i).val < (σ j).val) : z j-p j ≤ z i-p i := by
      have hj := h (.inr (i,j))
      simp only [form,base,offset,Fin.lt_def,show ¬ (σ j).val < (σ i).val from by omega,ite_false] at hj
      omega
    let S := univ.filter (fun i => z i = p i)
    by_cases emp : S.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun j => (σ j).val) emp
      have he := (mem_filter.mp hi).2
      refine ⟨(σ i).val,(σ i).isLt.le,?_⟩
      ext j
      unfold chain
      split
      · next hj =>
        exact (bit j).resolve_left (fun e => hj.not_ge (hmin j (mem_filter.mpr ⟨mem_univ _,e⟩)))
      · next hj =>
        rcases lt_or_eq_of_le (le_of_not_gt hj) with a|a
        · have hh := mono i j a
          have := bit j
          omega
        · rw [← σ.injective (Fin.ext a),add_zero,he]
    · refine ⟨d,le_rfl,?_⟩
      ext j
      simp only [chain,(σ j).isLt,ite_true]
      exact (bit j).resolve_left (fun e => emp ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  · rintro ⟨k,_,rfl⟩ a
    cases a with
    | inl i => simp [chain,form,base,offset]; omega
    | inr ij =>
      obtain ⟨i,j⟩ := ij
      simp only [base,form,offset,chain,Fin.lt_def]
      split_ifs <;> omega

theorem plane_affine (p x y : IV d) (σ : Equiv.Perm (Fin d)) :
    plane p σ (x+y) + plane p σ 0 = plane p σ x + plane p σ y := by
  unfold plane
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  cases a with
  | inl i => simp only [form,Pi.add_apply,Pi.zero_apply]; ring
  | inr ij => obtain ⟨i,j⟩ := ij; simp only [form,Pi.add_apply,Pi.zero_apply]; ring

#print axioms support
#print axioms tight
#print axioms plane_affine

/-- The row with final coordinate +1, evaluated at an integral unknown. -/
def value (p : IV d) (σ : Equiv.Perm (Fin d)) (x : IV d × ℤ) (k : ℕ) :=
  (∑ i, chain p σ k i * x.1 i) + x.2

lemma difference (p : IV d) (σ : Equiv.Perm (Fin d)) (x : IV d × ℤ) (i : Fin d) :
    value p σ x ((σ i).val+1) - value p σ x (σ i).val = x.1 i := by
  unfold value
  rw [add_sub_add_right_eq_sub,← sum_sub_distrib]
  rw [sum_eq_single i]
  · simp [chain,add_mul]
  · intro j _ ne
    have h : (σ j).val ≠ (σ i).val := fun e => ne (σ.injective (Fin.ext e))
    have q : (σ j).val < (σ i).val+1 ↔ (σ j).val < (σ i).val := by omega
    simp [chain,q]
  · simp

/-- The chain row map has a unique integral preimage for every integral RHS.
The negative last column amounts to changing the sign of the last unknown. -/
theorem unimodular (p : IV d) (σ : Equiv.Perm (Fin d)) (b : ℕ → ℤ) :
    ∃! x : IV d × ℤ, ∀ k ≤ d, value p σ x k = b k := by
  let u : IV d := fun i => b ((σ i).val+1) - b (σ i).val
  let x : IV d × ℤ := (u,b 0 - ∑ i, chain p σ 0 i * u i)
  have start : value p σ x 0 = b 0 := by simp [value,x]
  refine ⟨x,?_,?_⟩
  · intro k hk
    induction k with
    | zero => exact start
    | succ k ih =>
      have prev := ih (by omega)
      obtain ⟨i,hi⟩ := σ.surjective (⟨k,hk⟩ : Fin d)
      have h := difference p σ x i
      change _ = b ((σ i).val+1) - b (σ i).val at h
      rw [hi] at h
      simp only at h
      omega
  intro y hy
  have first : y.1 = x.1 := by
    ext i
    rw [← difference p σ y i,hy _ (σ i).isLt,hy _ (σ i).isLt.le]
  have h := hy 0 (Nat.zero_le d)
  unfold value at h start
  rw [first] at h
  exact Prod.ext first (by omega)

#print axioms unimodular
end Grid
