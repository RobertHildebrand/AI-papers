import Grid
open Finset
namespace Grid
variable {I J : Type} [Fintype I]

/-- A convex combination of other points in a common residue class
produces both endpoints of a nonconstant integral symmetric step. -/
theorem symmetric_step [DecidableEq I] (r : ℕ) (hr : 1 ≤ r)
    (hi : Fintype.card I ≤ r+1)
    (x : J → ℤ) (y : I → J → ℤ) (u : I → J → ℤ)
    (other : ∀ i, y i ≠ x)
    (cong : ∀ i j, y i j = x j + (r:ℤ)*u i j)
    (w : I → ℝ) (pos : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = 1) (bary : ∀ j, ∑ i, w i * y i j = (x j:ℝ)) :
    ∃ (a : I) (v : I → ℝ) (t : ℝ), u a ≠ 0 ∧
      (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (∀ j, (x j:ℝ) - u a j = ∑ i, v i * y i j) ∧
      (∀ j, (x j:ℝ) + u a j = (1-t)*x j + t*y a j) := by
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  have hex : ∃ a, 1 ≤ ((r:ℝ)+1)*w a := by
    by_contra! h
    have hn : (univ : Finset I).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at mass
      norm_num at mass
    have ht := sum_lt_sum_of_nonempty hn (fun i _ => h i)
    rw [← mul_sum,mass,sum_const,card_univ,nsmul_eq_mul] at ht
    have hi' : (Fintype.card I:ℝ) ≤ r+1 := by exact_mod_cast hi
    linarith
  obtain ⟨a,ha⟩ := hex
  let v := fun i => (((r:ℝ)+1)*w i - if i = a then 1 else 0)/r
  have hc (j : J) : (y a j:ℝ) = x j + (r:ℝ)*u a j := by exact_mod_cast cong a j
  refine ⟨a,v,1/r,?_,?_,?_,by positivity,(div_le_one hp).mpr hr1,?_,?_⟩
  · intro h
    apply other a
    funext j
    simp [cong,h]
  · intro i
    apply div_nonneg _ hp.le
    by_cases h : i = a
    · subst i; simp only [if_true]; linarith
    · rw [if_neg h,sub_zero]; exact mul_nonneg (by positivity) (pos i)
  · unfold v
    rw [← sum_div,sum_sub_distrib,← mul_sum,mass]
    simp [hp.ne']
  · intro j
    unfold v
    simp only [div_mul_eq_mul_div,← sum_div,sub_mul,mul_assoc,ite_mul,one_mul,zero_mul]
    rw [sum_sub_distrib,← mul_sum,bary,sum_ite_eq',if_pos (mem_univ a),hc]
    field_simp; ring
  · intro j
    rw [hc]; field_simp; ring

/-- Integer combinations of disjoint blocks below a norm threshold
have support only on lighter blocks. -/
theorem support (m : I → ℕ) (a : I → ℤ) (t : ℕ)
    (h : ∑ i, (a i).natAbs * m i < t) (j : I) (hj : t ≤ m j) : a j = 0 := by
  by_contra ha
  have hl := single_le_sum (f := fun i => (a i).natAbs * m i)
    (fun i _ => Nat.zero_le _) (mem_univ j)
  have h1 : 1 ≤ (a j).natAbs := Int.natAbs_pos.mpr ha
  have hm := Nat.mul_le_mul_right (m j) h1
  rw [one_mul] at hm
  exact (not_le_of_gt h) (hj.trans (hm.trans hl))
end Grid
