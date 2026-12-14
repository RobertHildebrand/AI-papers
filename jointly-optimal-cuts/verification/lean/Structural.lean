import Mathlib
open scoped BigOperators
namespace JointCuts

/-- Internal edge weights of a fractional tournament. -/
theorem tournament_internal_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (D : ι → ι → ℝ) (hz : ∀ a, D a a = 0)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → D a b+D b a=1) :
    2*(∑ a ∈ S, ∑ b ∈ S, D a b) = (S.card : ℝ)*((S.card : ℝ)-1) := by
  have hswap : (∑ a ∈ S, ∑ b ∈ S, D b a) = ∑ a ∈ S, ∑ b ∈ S, D a b :=
    Finset.sum_comm
  have hrow (a : ι) (ha : a ∈ S) :
      ∑ b ∈ S, (D a b+D b a) = (S.card : ℝ)-1 := by
    calc
      _ = ∑ b ∈ S, if b=a then (0 : ℝ) else 1 := by
        apply Finset.sum_congr rfl
        intro b hb
        split_ifs with heq
        · subst b; simp [hz]
        · exact hpair a ha b hb (Ne.symm heq)
      _ = (S.card : ℝ)-1 := by
        simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.filter_ne']
        rw [Finset.card_erase_of_mem ha]
        rw [Nat.cast_sub (Finset.one_le_card.mpr ⟨a, ha⟩)]
        norm_num
  have hh : (∑ a ∈ S, ∑ b ∈ S, (D a b+D b a)) =
      (S.card : ℝ)*((S.card : ℝ)-1) := by
    calc
      _ = ∑ a ∈ S, ((S.card : ℝ)-1) := Finset.sum_congr rfl hrow
      _ = _ := by simp <;> ring
  simp only [Finset.sum_add_distrib] at hh
  rw [hswap] at hh
  linarith

/-- The counting step in cyclic-subadditivity majorization. -/
theorem tournament_row_bound {ι : Type*} [DecidableEq ι] (U S : Finset ι)
    (hSU : S ⊆ U) (D : ι → ι → ℝ) (v : ι → ℝ) (m : ℝ) (hm : 0 < m)
    (hz : ∀ a, D a a = 0)
    (hn : ∀ a ∈ S, ∀ b ∈ U, 0 ≤ D a b)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → D a b+D b a=1)
    (hrow : ∀ a ∈ S, ∑ b ∈ U, D a b = m*v a-1) :
    (S.card : ℝ)*((S.card : ℝ)+1)/(2*m) ≤ ∑ a ∈ S, v a := by
  have hle : (∑ a ∈ S, ∑ b ∈ S, D a b) ≤ ∑ a ∈ S, ∑ b ∈ U, D a b := by
    apply Finset.sum_le_sum
    intro a ha
    exact Finset.sum_le_sum_of_subset_of_nonneg hSU (fun b hb _ => hn a ha b hb)
  have hh := tournament_internal_sum S D hz hpair
  have hr : (∑ a ∈ S, ∑ b ∈ U, D a b) = m*(∑ a ∈ S, v a)-(S.card : ℝ) := by
    calc
      _ = ∑ a ∈ S, (m*v a-1) := Finset.sum_congr rfl hrow
      _ = _ := by simp [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hr] at hle
  apply (div_le_iff₀ (by positivity : 0 < 2*m)).2
  nlinarith

/-- Row identity supplied by translation invariance of a finite group sum. -/
theorem cyclic_defect_row {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (v : G → ℝ) (hz : v 0=0) (hsym : ∀ a ≠ 0, v a+v (-a)=1)
    (a : G) (ha : a ≠ 0) :
    ∑ b ∈ Finset.univ.erase 0, (v a+v (b-a)-v b) = (Fintype.card G : ℝ)*v a-1 := by
  have hshift : (∑ b : G, v (b-a)) = ∑ b : G, v b := by
    simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-a)) v
  have hfull : (∑ b : G, (v a+v (b-a)-v b)) = (Fintype.card G : ℝ)*v a := by
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift]
  have he := Finset.sum_erase_add (Finset.univ : Finset G)
    (fun b => v a+v (b-a)-v b) (Finset.mem_univ (0 : G))
  simp only [zero_sub, hz, sub_zero] at he
  rw [hsym a ha, hfull] at he
  linarith

/-- The subset inequality in the cyclic majorization theorem, valid for any finite abelian group. -/
theorem cyclic_subset_majorization {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (v : G → ℝ) (hz : v 0=0) (hsym : ∀ a ≠ 0, v a+v (-a)=1)
    (hsub : ∀ a b, v (a+b) ≤ v a+v b) (S : Finset G) (hzero : (0 : G) ∉ S) :
    (S.card : ℝ)*((S.card : ℝ)+1)/(2*(Fintype.card G : ℝ)) ≤ ∑ a ∈ S, v a := by
  apply tournament_row_bound (Finset.univ.erase 0) S
    (by intro a ha; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; intro h; subst a; exact hzero ha)
    (fun a b => v a+v (b-a)-v b) v (Fintype.card G)
    (by exact_mod_cast Fintype.card_pos)
  · intro a; simp [hz]
  · intro a ha b hb
    have h := hsub a (b-a)
    simp only [add_sub_cancel] at h
    linarith
  · intro a ha b hb hab
    have hd : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have h := hsym (b-a) hd
    simp only [neg_sub] at h
    linarith
  · intro a ha
    exact cyclic_defect_row v hz hsym a (by intro h; subst a; exact hzero ha)


/-- Total sum from the symmetry equations. -/
theorem cyclic_total_sum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (v : G → ℝ) (hz : v 0=0) (hsym : ∀ a ≠ 0, v a+v (-a)=1) :
    ∑ a ∈ Finset.univ.erase 0, v a = ((Fintype.card G : ℝ)-1)/2 := by
  have hneg : (∑ a : G, v (-a)) = ∑ a : G, v a := Equiv.sum_comp (Equiv.neg G) v
  have hp : (∑ a : G, (v a+v (-a))) = (Fintype.card G : ℝ)-1 := by
    calc
      _ = ∑ a : G, if a=0 then (0 : ℝ) else 1 := by
        apply Finset.sum_congr rfl
        intro a ha
        split_ifs with h
        · subst a; simp [hz]
        · exact hsym a h
      _ = _ := by
        simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.filter_ne']
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0)]
        rw [Nat.cast_sub (by exact Fintype.card_pos), Nat.cast_one]
        rfl
  simp only [Finset.sum_add_distrib, hneg] at hp
  have he := Finset.sum_erase_add (Finset.univ : Finset G) v (Finset.mem_univ (0 : G))
  rw [hz, add_zero] at he
  rw [he]
  linarith

/-- The prefix inequality for any distinct enumeration of k nonzero elements.
In particular the enumeration may choose the k smallest values. -/
theorem cyclic_enumerated_prefix {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (v : G → ℝ) (hz : v 0=0) (hsym : ∀ a ≠ 0, v a+v (-a)=1)
    (hsub : ∀ a b, v (a+b) ≤ v a+v b) (k : ℕ) (f : Fin k → G)
    (hf : Function.Injective f) (hf0 : ∀ i, f i ≠ 0) :
    (k : ℝ)*((k : ℝ)+1)/(2*(Fintype.card G : ℝ)) ≤ ∑ i, v (f i) := by
  have hh := cyclic_subset_majorization v hz hsym hsub (Finset.univ.image f) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i; exact hf0 i)
  simpa [Finset.card_image_of_injective _ hf, Finset.sum_image, hf.injOn] using hh

#print axioms cyclic_total_sum
#print axioms cyclic_enumerated_prefix
#print axioms cyclic_subset_majorization
end JointCuts
