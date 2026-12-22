import BFlag
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

open Submodule
def cols2 (a : J → J → ℤ) (s : Finset J) :=
  span (ZMod 2) ((fun j => red 2 (a j)) '' (s : Set J))

omit [Fintype J] [DecidableEq J] in
theorem two_mem {a : J → J → ℤ} {s : Finset J} {j} (hj : j ∈ s) :
    red 2 (a j) ∈ cols2 a s := subset_span ⟨j,hj,rfl⟩

omit [Fintype J] [DecidableEq J] in
theorem cols_le (a : J → J → ℤ) (s : Finset J) :
    Module.finrank (ZMod 2) (cols2 a s) ≤ s.card := by
  unfold cols2
  rw [Set.image_eq_range]
  simpa only [Fintype.card_coe] using
    (finrank_range_le_card (R:=ZMod 2) (fun j : ↥s => red 2 (a j.val)))

theorem greedy (e : J ≃ Fin (Fintype.card J)) (P : J → Set (J → ℤ))
    (hp : ∀ j, (e j).val < Module.finrank (ZMod 2) (span (ZMod 2) (red 2 '' P j)))
    (s : Finset J) : ∃ a : J → J → ℤ, (∀ j ∈ s, a j ∈ P j) ∧
    s.card ≤ Module.finrank (ZMod 2) (cols2 a s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨0,by simp,by simp⟩
    obtain ⟨j,hj,hm⟩ := exists_max_image s (fun j => (e j).val) hn
    let r := s.erase j
    obtain ⟨a,ha,hr⟩ := ih r (erase_ssubset hj)
    have bound : r.card ≤ (e j).val := by
      rw [← card_range (e j).val]
      apply card_le_card_of_injOn (fun i => (e i).val)
      · intro i hi
        obtain ⟨ne,mem⟩ := mem_erase.mp hi
        exact mem_range.mpr (lt_of_le_of_ne (hm _ mem) (fun eq => ne (e.injective (Fin.ext eq))))
      · exact fun _ _ _ _ h => e.injective (Fin.ext h)
    obtain ⟨z,hz,ne⟩ : ∃ z ∈ P j, red 2 z ∉ cols2 a r := by
      by_contra! bad
      have sub : span (ZMod 2) (red 2 '' P j) ≤ cols2 a r := by
        apply span_le.mpr
        rintro _ ⟨x,hx,rfl⟩
        exact bad x hx
      exact (hp j).not_ge ((finrank_mono sub).trans ((cols_le a r).trans bound))
    let b := Function.update a j z
    have he (i : J) (hne : i ≠ j) : b i = a i := Function.update_of_ne hne _ _
    have hej : b j = z := Function.update_self _ _ _
    refine ⟨b,?_,?_⟩
    · intro i hi
      by_cases h : i = j
      · subst i; rw [hej]; exact hz
      rw [he i h]
      exact ha i (mem_erase.mpr ⟨h,hi⟩)
    have sub : cols2 a r < cols2 b s := by
      refine lt_of_le_not_ge (span_le.mpr ?_) ?_
      · rintro _ ⟨i,hi,rfl⟩
        obtain ⟨hne,hmem⟩ := mem_erase.mp hi
        change red 2 (a i) ∈ cols2 b s
        rw [← he i hne]; exact two_mem hmem
      · intro h
        exact ne (hej ▸ (show red 2 (b j) ∈ cols2 a r from h (two_mem hj)))
    have hlt := finrank_lt_finrank_of_lt sub
    have hcard : r.card + 1 = s.card := card_erase_add_one hj
    omega

theorem levels_basis (e : J ≃ Fin (Fintype.card J)) (D : ℕ → Set (J → ℤ))
    (hd : Antitone D) (T : ℕ) :
    ∃ a : J → J → ℤ, Function.Bijective (lin a) ∧
      ∀ j, 0 < level D T (e j) → a j ∈ D (level D T (e j) - 1) := by
  let w := fun j => level D T (e j)
  let P := fun j => if w j = 0 then Set.univ else D (w j - 1)
  have hp (j) : (e j).val < Module.finrank (ZMod 2) (span (ZMod 2) (red 2 '' P j)) := by
    unfold P
    by_cases hj : w j = 0
    · rw [if_pos hj]
      have im : (red 2 '' (Set.univ : Set (J → ℤ))) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        refine ⟨fun i => (x i).val,Set.mem_univ _,?_⟩
        ext i; simp [red]
      rw [im,span_univ,finrank_top,Module.finrank_pi]; exact (e j).isLt
    · rw [if_neg hj]
      change (e j).val < rank D (w j - 1)
      by_contra! bad
      have sub : ((range T).filter fun k => (e j).val < rank D k) ⊆ range (w j-1) := by
        intro k hk
        apply mem_range.mpr
        by_contra! g
        exact (mem_filter.mp hk).2.not_ge ((finrank_mono
          (show W D k ≤ W D (w j-1) from span_mono (Set.image_mono (hd g)))).trans bad)
      have hh : w j ≤ w j-1 := (card_le_card sub).trans (card_range _).le
      omega
  obtain ⟨a,ha,hr⟩ := greedy e P hp univ
  refine ⟨a,lift_basis a ?_,fun i hi => ?_⟩
  · have he : cols2 a univ = ⊤ := eq_of_le_of_finrank_le le_top (by
      rw [finrank_top,Module.finrank_pi];simpa using hr)
    simpa [cols2] using he
  · have g := ha i (mem_univ _)
    simpa [P,show w i ≠ 0 from hi.ne',w,hi.ne'] using g
end Body
