import Split
import Mathlib.Data.Finset.Max
namespace Temporal
open Finset
variable {I : Type} [Fintype I] {m : ℕ}
def Schedule (release work : I → ℝ) (a : I → Fin m) (H : ℝ) :=
  ∃ start : I → ℝ, (∀ i, release i ≤ start i ∧ start i + work i ≤ H) ∧
    ∀ i j, i ≠ j → a i = a j →
      start i + work i ≤ start j ∨ start j + work j ≤ start i

omit [Fintype I] in
theorem interval (s : Finset I) (start work : I → ℝ) (L H : ℝ)
    (hw : ∀ i, 0 < work i)
    (inside : ∀ i ∈ s, L ≤ start i ∧ start i + work i ≤ H)
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      start i + work i ≤ start j ∨ start j + work j ≤ start i)
    (lh : L ≤ H) : L + ∑ j ∈ s, work j ≤ H := by
  classical
  induction s using Finset.strongInductionOn generalizing H with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨k,hk,top⟩ := exists_max_image s start h
      have e := inside k hk
      have f := ih (s.erase k) (erase_ssubset hk) (start k)
        (fun i hi => by
          obtain ⟨ne,mem⟩ := mem_erase.mp hi
          refine ⟨(inside i mem).1,?_⟩
          exact (dis i mem k hk ne).resolve_right (by linarith [top i mem,hw k]))
        (fun i hi j hj => dis i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)) e.1
      rw [← sum_erase_add s work hk]
      linarith [e.2]
    · rw [not_nonempty_iff_eq_empty.mp h]; simpa using lh

theorem suffix (release work : I → ℝ) (a : I → Fin m) (r : I → ℕ) (H : ℝ)
    (hw : ∀ i, 0 < work i) (inj : Function.Injective r)
    (mono : ∀ i j, r i ≤ r j → release i ≤ release j) :
    Schedule release work a H ↔
    ∀ i, release i + (∑ j, if a j = a i ∧ r i ≤ r j then work j else 0) ≤ H := by
  classical
  let S (i : I) := univ.filter (fun j => a j = a i ∧ r i ≤ r j)
  constructor
  · rintro ⟨v,h,d⟩ i
    rw [← sum_filter]
    apply interval (S i) v work _ _ hw
    · intro j hj
      exact ⟨le_trans (mono _ _ (mem_filter.mp hj).2.2) (h j).1,(h j).2⟩
    · intro j hj k hk ne
      exact d j k ne ((mem_filter.mp hj).2.1.trans (mem_filter.mp hk).2.1.symm)
    · linarith [(h i).1,(h i).2,hw i]
  intro h
  let v (i : I) := H - ∑ j ∈ S i, work j
  have after (i j : I) (e : a i = a j) (lt : r i < r j) : v i + work i ≤ v j := by
    have sub : S j ⊆ (S i).erase i := by
      intro k hk
      obtain ⟨mem,eq,le⟩ := mem_filter.mp hk
      exact mem_erase.mpr ⟨by intro h'; subst k; omega,
        mem_filter.mpr ⟨mem,eq.trans e.symm,by omega⟩⟩
    have hle := sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => (hw k).le)
    unfold v
    rw [← sum_erase_add (S i) work (show i ∈ S i by simp [S])]
    linarith
  refine ⟨v,?_,?_⟩
  · intro i
    specialize h i
    rw [← sum_filter] at h
    have low := single_le_sum (f := work) (fun j _ => (hw j).le)
      (show i ∈ S i by simp [S])
    change release i + (∑ j ∈ S i, work j) ≤ H at h
    unfold v; constructor <;> linarith
  · intro i j ne eq
    rcases lt_trichotomy (r i) (r j) with l|l|l
    · exact Or.inl (after i j eq l)
    · exact False.elim (ne (inj l))
    · exact Or.inr (after j i eq.symm l)
#print axioms suffix
end Temporal
