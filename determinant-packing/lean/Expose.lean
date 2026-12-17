import LayerRank
open Delta Finset
noncomputable section
namespace Layers
variable {n r m : ℕ} {F : Fin r → IV n} {e : Fin r → ℕ} {s t : IV n}

def level (a : ℤ) := Nat.find (show ∃ j : ℕ, a < (2:ℤ)^j from
  pow_unbounded_of_one_lt a (by decide))

lemma level_lt (a : ℤ) : a < (2:ℤ)^level a := by unfold level; exact Nat.find_spec (show ∃ j : ℕ, a < (2:ℤ)^j from pow_unbounded_of_one_lt a (by decide))
lemma level_le {a : ℤ} {j : ℕ} (h : a < (2:ℤ)^j) : level a ≤ j := Nat.find_min' _ h

def cost (s : IV n) (m : ℕ) (t : IV n) :=
  ∑ i, (1+(n:ℤ)*2^m)^(m-level (s i)) * t i

theorem exposure (hp : passes F e s m) (ht : same F e s t)
    (bound : ∀ i, s i < (2:ℤ)^m) (nonneg : ∀ i, 0 ≤ t i) (ne : t ≠ s) :
    cost s m s < cost s m t := by
  classical
  let D := univ.filter fun i => t i ≠ s i
  have nd : D.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨a,ha,minimal⟩ := exists_min_image D (fun i => level (s i)) nd
  let j := level (s a)
  have jm : j ≤ m := level_le (bound a)
  have ag (k : ℕ) (hk : k < j) (i : Fin n) (hi : s i < (2:ℤ)^k) : t i = s i := by
    by_contra neq
    exact hk.not_ge ((minimal i (mem_filter.mpr ⟨mem_univ _,neq⟩)).trans (level_le hi))
  have div := lift hp ht j jm ag
  have inc (i : Fin n) (hi : level (s i) ≤ j) : s i ≤ t i :=
    first_increase (nonneg i) ((level_lt _).trans_le
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hi)) (div i)
  have gain : s a < t a := lt_of_le_of_ne (inc a le_rfl) (mem_filter.mp ha).2.symm
  let B : ℤ := 1+(n:ℤ)*2^m
  have hb : 1 ≤ B := by unfold B; exact le_add_of_nonneg_right (by positivity)
  have pb : 0 < B := by omega
  let W (i : Fin n) := B^(m-level (s i))
  by_cases last : j = m
  · exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
      (inc i ((level_le (bound i)).trans_eq last.symm : level (s i) ≤ j)) (show 0 ≤ W i by unfold W; positivity))
      ⟨a,mem_univ _,mul_lt_mul_of_pos_left gain (show 0 < W a by unfold W; positivity)⟩
  let R := B^(m-j-1)
  have rp : 0 < R := by unfold R; positivity
  have wa : W a = R*B := by
    change B^(m-j) = B^(m-j-1)*B
    rw [← pow_succ,show m-j-1+1=m-j by omega]
  have point (i : Fin n) :
      (if i=a then W a else 0) - R*2^m ≤ W i * t i - W i * s i := by
    have wi : 0 ≤ W i := by unfold W; positivity
    rw [← mul_sub]
    by_cases ia : i=a
    · subst i
      simp only [ite_true]
      exact (sub_le_self _ (by positivity)).trans (le_mul_of_one_le_right wi (by omega))
    simp only [ia,ite_false,zero_sub]
    by_cases h : level (s i) ≤ j
    · exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg wi (sub_nonneg.mpr (inc i h)))
    have wr : W i ≤ R := pow_le_pow_right₀ hb (by omega : m-level (s i) ≤ m-j-1)
    have u := mul_le_mul_of_nonneg_left (bound i).le wi
    have v := mul_le_mul_of_nonneg_right wr (by positivity : (0:ℤ) ≤ 2^m)
    rw [mul_sub]
    linarith [mul_nonneg wi (nonneg i)]
  have total := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq',sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at total
  simp only [mem_univ,ite_true,wa] at total
  have eq : R*B - (n:ℤ)*(R*2^m) = R := by unfold B; ring
  rw [eq] at total
  exact sub_pos.mp (rp.trans_le total)
#print axioms exposure
end Layers
