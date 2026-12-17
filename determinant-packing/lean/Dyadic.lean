import Imports
open Finset
noncomputable section
namespace Dyadic
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℕ
def box (j : Vec n) := Fintype.piFinset (fun i => range (2 ^ j i))
def size (j : Vec n) : ℝ := ∏ i, (2:ℝ) ^ j i
lemma size_pos (j : Vec n) : 0 < size j := prod_pos fun _ _ => by positivity
lemma volume (j : Vec n) : ((box j).card : ℝ) = size j := by
  simp [box, size, Fintype.card_piFinset]
lemma mem {j x : Vec n} : x ∈ box j ↔ ∀ i, x i < 2 ^ j i := by
  simp [box, Fintype.mem_piFinset]
lemma capacity {G : Type} [DecidableEq G] (φ : Vec n → G)
    (F : Finset (Vec n)) (T : Finset G) (m : ℕ)
    (ht : ∀ x ∈ F, φ x ∈ T)
    (hm : ∀ t, (F.filter fun x => φ x = t).card ≤ m) :
    F.card ≤ T.card * m := by
  have e := sum_card_fiberwise_eq_card_filter F T φ
  rw [filter_true_of_mem ht] at e
  rw [← e]
  simpa using sum_le_card_nsmul T (fun t => (F.filter fun x => φ x = t).card) m
    (fun t _ => hm t)

variable {G : Type} [AddCommGroup G] [DecidableEq G]
def capped (φ : Vec n →+ G) (h : Vec n) (m : ℕ) :=
  ∀ t, ((box h).filter fun x => φ x = t).card ≤ m

lemma tile (φ : Vec n →+ G) (F : Finset (Vec n)) (t : G)
    (j h : Vec n) (m : ℕ) (le : ∀ i, h i ≤ j i)
    (hf : ∀ x ∈ F, φ x = t) (hb : F ⊆ box j) (hc : capped φ h m) :
    (F.card : ℝ) * size h ≤ size j * m := by
  let q := fun x : Vec n => fun i => x i / 2 ^ h i
  let r := fun x : Vec n => fun i => x i % 2 ^ h i
  let d := fun y : Vec n => fun i => 2 ^ h i * y i
  have eq (x : Vec n) : r x + d (q x) = x := funext fun i => Nat.mod_add_div _ _
  have H : F.card ≤ (box (j-h)).card * m := by
    apply capacity q
    · intro x hx
      apply mem.mpr
      intro i
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [← pow_add, Pi.sub_apply, Nat.sub_add_cancel (le i)]
      exact mem.mp (hb hx) i
    · intro y
      refine le_trans (card_le_card_of_injOn r ?_ ?_) (hc (t - φ (d y)))
      · intro x hx
        obtain ⟨hx,hy⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨mem.mpr (fun i => Nat.mod_lt _ (by positivity)), ?_⟩
        apply eq_sub_iff_add_eq.mpr
        rw [← map_add, ← hy, eq, hf x hx]
      · intro x hx z hz e
        have a := (mem_filter.mp hx).2
        have b := (mem_filter.mp hz).2
        exact (eq x).symm.trans (by rw [a, e, ← b, eq])
  have E : size (j-h) * size h = size j := by
    unfold size
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [← pow_add, Pi.sub_apply, Nat.sub_add_cancel (le i)]
  have H' : (F.card : ℝ) ≤ ((box (j-h)).card : ℝ) * m := by exact_mod_cast H
  rw [volume] at H'
  exact (mul_le_mul_of_nonneg_right H' (size_pos h).le).trans_eq
    (by rw [mul_right_comm, E])

def w (b j : ℕ) : ℝ := (if j = b then 1 else 3/4) * (1/4:ℝ)^j
lemma wp (b j : ℕ) : 0 ≤ w b j := by unfold w; split <;> positivity
lemma tail (b h : ℕ) (hh : h ≤ b) :
    ∑ j ∈ range (b+1), (if h ≤ j then w b j else 0) = (1/4:ℝ)^h := by
  induction b generalizing h with
  | zero => obtain rfl : h = 0 := (by omega); simp [w]
  | succ b ih =>
    rw [sum_range_succ]
    by_cases he : h ≤ b
    · have H := ih h he
      rw [sum_range_succ] at H
      rw [sum_range_succ]
      have e : ∀ j ∈ range b, w (b+1) j = w b j := by
        intro j hj
        have h' := mem_range.mp hj
        simp [w, show j ≠ b+1 by omega, h'.ne]
      rw [sum_congr (s₂ := range b) (g := fun j => if h ≤ j then w b j else 0)
        rfl (fun i hi => by rw [e i hi])]
      rw [ite_eq_left he, ite_eq_left hh, ← H, ite_eq_left he]
      simp only [w, Nat.left_eq_add, one_ne_zero, ↓reduceIte, pow_succ]
      ring
    · rw [sum_eq_zero (fun j hj => ite_eq_right (by have := mem_range.mp hj; omega)), zero_add,
        ite_eq_left hh, show h = b+1 by omega]
      simp [w]
lemma mass (b : ℕ) :
    ∑ j ∈ range (b+1), w b j * 2^j = 3/2 - (1/2:ℝ)^(b+1) := by
  induction b with
  | zero => norm_num [w]
  | succ b ih =>
    rw [sum_range_succ] at ih
    rw [sum_range_succ, sum_range_succ]
    rw [sum_congr (s₂ := range b) (g := fun j => w b j * 2^j) rfl (by
      intro j hj
      have h' := mem_range.mp hj
      simp [w, show j ≠ b+1 by omega, h'.ne])]
    have e : (1/4:ℝ)^b * 2^b = (1/2:ℝ)^b := by rw [← mul_pow]; norm_num
    simp only [w, Nat.left_eq_add, one_ne_zero, ↓reduceIte, pow_succ] at ih ⊢
    linarith

def J (n b : ℕ) := Fintype.piFinset (fun _ : Fin n => range (b+1))
def weight (b : ℕ) (j : Vec n) := ∏ i, w b (j i)
lemma total (n b : ℕ) :
    ∑ j ∈ J n b, weight b j * size j = (3/2 - (1/2:ℝ)^(b+1))^n := by
  have e := Finset.prod_univ_sum (fun _ : Fin n => range (b+1))
    (fun _ j => w b j * (2:ℝ)^j)
  simpa [mass, prod_mul_distrib, weight, size, J] using e.symm
lemma contribution (h : Vec n) (b : ℕ) (hh : ∀ i, h i ≤ b) :
    ∑ j ∈ J n b, (if (∀ i, h i ≤ j i) then weight b j else 0) =
      1 / (size h)^2 := by
  classical
  have e := Finset.prod_univ_sum (fun _ : Fin n => range (b+1))
    (fun i j => if h i ≤ j then w b j else 0)
  simp only [prod_ite_zero, mem_univ, forall_const] at e
  unfold J weight
  rw [← e]
  unfold size
  rw [← Finset.prod_pow, ← Finset.prod_const_one (s := (univ : Finset (Fin n))) (M := ℝ),
    ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [tail b _ (hh i), pow_right_comm]
  norm_num [div_pow]

lemma local_bound (φ : Vec n →+ G) (F : Finset (Vec n)) (t : G)
    (j : Vec n) (h : Vec n → Vec n) (m : Vec n → ℕ)
    (hf : ∀ x ∈ F, φ x = t) (hb : F ⊆ box j)
    (hl : ∀ x ∈ F, ∀ i, h x i ≤ j i)
    (hc : ∀ x ∈ F, capped φ (h x) (m x)) (hp : ∀ x ∈ F, 0 < m x) :
    ∑ x ∈ F, size (h x) / m x ≤ size j := by
  rcases F.eq_empty_or_nonempty with rfl | hn
  · simpa using (size_pos j).le
  have pos : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  apply le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  have H := sum_le_card_nsmul F (fun x => (F.card : ℝ) * (size (h x) / m x))
    (size j) (by
      intro x hx
      rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hp x hx)]
      exact tile φ F t j (h x) (m x) (hl x hx) hf hb (hc x hx))
  simpa only [nsmul_eq_mul] using H

/-- Arbitrary enclosing dyadic boxes, arbitrary positive upper bounds on occupancy. -/
theorem weighted [Fintype G] (φ : Vec n →+ G) (t : G) (F : Finset (Vec n))
    (h : Vec n → Vec n) (m : Vec n → ℕ) (b : ℕ)
    (hf : ∀ x ∈ F, φ x = t) (hb : ∀ x ∈ F, x ∈ box (h x))
    (hl : ∀ x ∈ F, ∀ i, h x i ≤ b)
    (hc : ∀ x ∈ F, capped φ (h x) (m x)) (hp : ∀ x ∈ F, 0 < m x) :
    ∑ x ∈ F, 1 / (m x : ℝ)^2 ≤
      Fintype.card G * (3/2 - (1/2:ℝ)^(b+1))^n := by
  classical
  let a := fun x => size (h x) / (m x : ℝ)
  let f := fun (x j : Vec n) => (if ∀ i, h x i ≤ j i then weight b j else 0) * a x
  have upper (j : Vec n) : ∑ x ∈ F, f x j ≤ weight b j * size j := by
    let T := F.filter (fun x => ∀ i, h x i ≤ j i)
    have sub : T ⊆ F := filter_subset _ _
    have L : ∀ x ∈ T, ∀ i, h x i ≤ j i := fun _ hx => (mem_filter.mp hx).2
    have B : T ⊆ box j := by
      intro x hx
      exact mem.mpr fun i => (mem.mp (hb x (sub hx)) i).trans_le
        (Nat.pow_le_pow_right (by decide) (L x hx i))
    have H := local_bound φ T t j h m (fun x hx => hf x (sub hx)) B L
      (fun x hx => hc x (sub hx)) (fun x hx => hp x (sub hx))
    have W : 0 ≤ weight b j := prod_nonneg fun _ _ => wp _ _
    have K := mul_le_mul_of_nonneg_left H W
    simp only [T, sum_filter, mul_sum, mul_ite, mul_zero] at K
    simpa only [f, a, ite_mul, zero_mul] using K
  have low (x : Vec n) (hx : x ∈ F) :
      1 / (m x : ℝ)^2 ≤ (Fintype.card G : ℝ) * ∑ j ∈ J n b, f x j := by
    have C := capacity φ (box (h x)) univ (m x) (fun _ _ => mem_univ _) (hc x hx)
    rw [card_univ] at C
    have D : size (h x) ≤ (Fintype.card G : ℝ) * m x := by
      rw [← volume]; exact_mod_cast C
    have M : 0 < (m x : ℝ) := by exact_mod_cast hp x hx
    have P := size_pos (h x)
    unfold f a
    rw [← sum_mul, contribution _ _ (hl x hx)]
    field_simp
    nlinarith
  refine (sum_le_sum low).trans ?_
  rw [← mul_sum, sum_comm, ← total]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => upper j) (by positivity)

#print axioms weighted
end Dyadic
