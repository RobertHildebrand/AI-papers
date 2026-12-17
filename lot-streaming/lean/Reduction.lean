import Split
namespace Reduction
open Finset
variable {m J : ℕ} (w : Fin J → ℕ) (B : ℕ)
abbrev Jobs (m J : ℕ) := Fin m ⊕ Fin J
def pack (m : ℕ) := ∃ f : Fin J → Fin m, ∀ i, (∑ j, if f j = i then w j else 0) ≤ B
def R := B+2
def C (m J : ℕ) := (m+J)*R B
def dur (m : ℕ) : Jobs m J → ℕ :=
  Sum.elim (fun i => C B m J - (i.val+1)*R B) w

theorem length (i : Fin m) :
    (i.val+1)*R B + dur w B m (.inl i) = C B m J := by
  exact Nat.add_sub_of_le (Nat.mul_le_mul_right (R B) (show i.val+1 ≤ m+J by omega))
theorem long (hj : 0 < J) (i : Fin m) : B < dur w B m (.inl i) := by
  have h := length w B i
  have e := Nat.mul_le_mul_right (R B) (show i.val+1+1 ≤ m+J by omega)
  rw [Nat.succ_mul (i.val+1)] at e
  unfold C R at h
  unfold R at e
  omega

theorem build (h : pack w B m) :
    Plain (dur w B m) m (R B) (C B m J+B) := by
  obtain ⟨f,hf⟩ := h
  let r : Jobs m J → ℕ := Sum.elim Fin.val (fun j => m+j.val)
  let a : Jobs m J → Fin m := Sum.elim id f
  refine ⟨r,a,?_,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [r] <;> omega
  · intro i
    cases i <;> simp [r]; omega
  intro x
  rw [Fintype.sum_sum_type]
  have ho : (∑ j : Fin J, if a (.inr j) = a x ∧ r x ≤ r (.inr j)
      then dur w B m (.inr j) else 0) ≤ B := by
    apply le_trans _ (hf (a x))
    apply sum_le_sum
    intro j _
    by_cases e : f j = a x <;> simp [a] at e <;> simp [a,e,dur]; split <;> simp
  cases x with
  | inl i =>
    have ha : (∑ k : Fin m, if a (.inl k) = a (.inl i) ∧ r (.inl i) ≤ r (.inl k)
        then dur w B m (.inl k) else 0) = dur w B m (.inl i) := by
      rw [sum_eq_single i]
      · simp
      · intro k _ ne; simp [a,ne]
      · simp
    rw [ha,← Nat.add_assoc]
    change (i.val+1)*R B + _ + _ ≤ _
    rw [length]
    exact Nat.add_le_add_left ho _
  | inr j =>
    have ha : (∑ k : Fin m, if a (.inl k) = a (.inr j) ∧ r (.inr j) ≤ r (.inl k)
        then dur w B m (.inl k) else 0) = 0 := by
      apply sum_eq_zero
      intro k _
      rw [ite_eq_right (by simp [r]; omega)]
    rw [ha,zero_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (show m+j.val+1 ≤ m+J by omega)) ho

theorem extract (hj : 0 < J) (h : Plain (dur w B m) m (R B) (C B m J+B)) :
    pack w B m := by
  obtain ⟨r,a,inj,_,time⟩ := h
  let b (i : Fin m) := a (.inl i)
  let part (i k : Fin m) := if b k = b i ∧ r (.inl i) ≤ r (.inl k)
      then dur w B m (.inl k) else 0
  let rest (i : Fin m) := ∑ j : Fin J, if a (.inr j) = b i ∧ r (.inl i) ≤ r (.inr j)
      then w j else 0
  have bound (i : Fin m) : (r (.inl i)+1)*R B + dur w B m (.inl i) +
      (∑ k ∈ univ.erase i, part i k) + rest i ≤ C B m J+B := by
    specialize time (.inl i)
    rw [Fintype.sum_sum_type] at time
    change (r (.inl i)+1)*R B + ((∑ k, part i k) + rest i) ≤ _ at time
    rw [← sum_erase_add _ _ (mem_univ i),show part i i = dur w B m (.inl i) by simp [part]] at time
    omega
  have fixed (i : Fin m) : r (.inl i) = i.val := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have h := bound i
      have l := length w B i
      rcases Nat.lt_trichotomy (r (.inl i)) i.val with lt|eq|gt
      · let k : Fin m := ⟨r (.inl i), by omega⟩
        have hk : k < i := lt
        have e : r (.inl k) = r (.inl i) := ih k hk
        have := Sum.inl.inj (inj e)
        exact False.elim ((ne_of_lt hk) this)
      · exact eq
      · have mul := Nat.mul_le_mul_right (R B) (show i.val+1+1 ≤ r (.inl i)+1 by omega)
        rw [Nat.succ_mul (i.val+1)] at mul
        have : B < R B := by unfold R; omega
        omega
  have cap (i : Fin m) : (∑ k ∈ univ.erase i, part i k) + rest i ≤ B := by
    have h := bound i
    rw [fixed,length] at h
    omega
  have neq (i k : Fin m) (lt : i < k) : b i ≠ b k := by
    intro eq
    have h := single_le_sum (f := part i) (fun _ _ => Nat.zero_le _)
      (show k ∈ univ.erase i from mem_erase.mpr ⟨(ne_of_lt lt).symm,mem_univ _⟩)
    have hk : part i k = dur w B m (.inl k) := by
      unfold part
      rw [ite_eq_left ⟨eq.symm,by rw [fixed,fixed]; omega⟩]
    rw [hk] at h
    have := cap i
    have := long w B hj k
    omega
  have sur : Function.Surjective b := by
    apply Function.Bijective.surjective
    apply (Fintype.bijective_iff_injective_and_card b).mpr
    refine ⟨?_,rfl⟩
    intro i k e
    rcases lt_trichotomy i k with l|l|l
    · exact False.elim (neq i k l e)
    · exact l
    · exact False.elim (neq k i l e.symm)
  have late (j : Fin J) : m ≤ r (.inr j) := by
    by_cases h : r (.inr j) < m
    · have e : r (.inl ⟨r (.inr j),h⟩) = r (.inr j) := fixed _
      cases inj e
    · omega
  refine ⟨fun j => a (.inr j),?_⟩
  intro q
  obtain ⟨i,rfl⟩ := sur q
  have h : rest i ≤ B := by have := cap i; omega
  have le (j : Fin J) : r (.inl i) ≤ r (.inr j) := by rw [fixed]; exact le_trans i.isLt.le (late j)
  simpa only [rest,le,and_true] using h

theorem reduction {allowed : ℝ → Prop} (one : allowed 1) (hj : 0 < J) :
    Split allowed (dur w B m) m (B+1) (C B m J+B) ↔ pack w B m := by
  have e := collapse one (dur w B m) m (B+1) B (by omega)
  simp only [Jobs,Fintype.card_sum,Fintype.card_fin] at e
  exact e.trans ⟨extract w B hj,build w B⟩
#print axioms reduction
end Reduction
