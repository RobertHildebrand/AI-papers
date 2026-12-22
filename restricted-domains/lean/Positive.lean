import Peeling
open Finset
noncomputable section
namespace Grid
variable {I X : Type} [Fintype I] [Fintype X]

def value (a : I → ℝ) (y : I → ℕ) := ∑ i, a i * y i

theorem perturb (u : X → I → ℕ) (x : X) (a : I → ℝ)
    (h : ∀ y, x ≠ y → value a (u y) < value a (u x)) :
    ∃ b : I → ℝ, (∀ i, b i ≠ 0) ∧ ∀ y, x ≠ y → value b (u y) < value b (u x) := by
  classical
  let z := fun i => if a i = 0 then (1:ℝ) else 0
  let L := fun y => value a (u x) - value a (u y)
  let D := fun y => value z (u y) - value z (u x)
  have aux (s : Finset X) : ∃ e : ℝ, 0 < e ∧ ∀ y ∈ s, x ≠ y → e * D y < L y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert y s _ ih =>
      obtain ⟨e,he,hs⟩ := ih
      by_cases hxy : x = y
      · refine ⟨e,he,?_⟩
        intro v hv hne
        exact hs v ((mem_insert.mp hv).resolve_left (fun eq => hne (hxy.trans eq.symm))) hne
      have hl : 0 < L y := sub_pos.mpr (h y hxy)
      have hd : 0 < |D y|+1 := by positivity
      let t := min e (L y/(|D y|+1))
      have ht : 0 < t := lt_min he (div_pos hl hd)
      refine ⟨t,ht,?_⟩
      intro v hv hne
      rcases mem_insert.mp hv with eq|hv
      · subst v
        have h1 : t * (|D y|+1) ≤ L y := (le_div_iff₀ hd).mp (min_le_right _ _)
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith [le_abs_self (D y)]) ht) h1
      · by_cases hv' : 0 ≤ D v
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) hv') (hs v hv hne)
        exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_ge hv'))
          (sub_pos.mpr (h v hne))
  obtain ⟨e,he,hs⟩ := aux univ
  let b := fun i => a i + e*z i
  refine ⟨b,?_,?_⟩
  · intro i
    by_cases hi : a i = 0 <;> simp [b,z,hi,he.ne']
  · have eq (y : X) : value b (u y) = value a (u y) + e * value z (u y) := by
      simp only [value,b,add_mul,sum_add_distrib,mul_sum,mul_assoc]
    intro y hy
    have hy' := hs y (mem_univ _) hy
    unfold D L at hy'
    rw [eq,eq]; linarith

def reflectBox (B : I → ℕ) (c : I → Bool) (y : I → ℕ) :=
  fun i => if c i then B i - y i else y i

/-- Offset coefficient one and strictly positive parameter coefficients. -/
theorem positive (u : X → I → ℕ) (B : I → ℕ) (bound : ∀ x i, u x i ≤ B i)
    (off : I) (sep : ∀ x, ∃ a, ∀ y, x ≠ y → value a (u y) < value a (u x)) :
    ∃ (c : I → Bool) (G : Finset X),
      Fintype.card X ≤ 2^Fintype.card I * G.card ∧
      (∀ x i, reflectBox B c (u x) i ≤ B i) ∧
      ∀ x ∈ G, ∃ t : I → ℝ, t off = 1 ∧ (∀ i, 0 < t i) ∧
      ∀ y, x ≠ y → value t (reflectBox B c (u y)) < value t (reflectBox B c (u x)) := by
  classical
  choose a ha using sep
  choose b hb hs using fun x => perturb u x (a x) (ha x)
  let color := fun x i => decide (b x i < 0)
  obtain ⟨c,hc⟩ := color_class color
  refine ⟨c,univ.filter (fun x => color x = c),?_,?_,?_⟩
  · simpa [Fintype.card_fun] using hc
  · intro x i
    unfold reflectBox
    split
    · exact Nat.sub_le _ _
    · exact bound x i
  intro x hx
  have he := (mem_filter.mp hx).2
  have hp : 0 < |b x off| := abs_pos.mpr (hb x off)
  let t := fun i => |b x i| / |b x off|
  refine ⟨t,div_self hp.ne',fun i => div_pos (abs_pos.mpr (hb x i)) hp,?_⟩
  intro y hne
  have eq : value t (reflectBox B c (u x)) - value t (reflectBox B c (u y)) =
      (value (b x) (u x) - value (b x) (u y)) / |b x off| := by
    unfold value
    rw [← sum_sub_distrib,← sum_sub_distrib,sum_div]
    apply sum_congr rfl
    intro i _
    rw [← he]
    by_cases hneg : b x i < 0
    · simp only [t,reflectBox,color,hneg,decide_true,if_true,abs_of_neg hneg,
        Nat.cast_sub (bound x i),Nat.cast_sub (bound y i)]
      ring
    · simp only [t,reflectBox,color,decide_eq_true_eq,hneg,if_false,abs_of_nonneg (le_of_not_gt hneg)]
      ring
  exact sub_pos.mp (eq.symm ▸ div_pos (sub_pos.mpr (hs x y hne)) hp)
end Grid
