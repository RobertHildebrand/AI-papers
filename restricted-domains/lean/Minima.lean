import Regions
open Finset Submodule
open scoped Classical
noncomputable section
namespace Grid
set_option maxHeartbeats 900000
variable {J N : Type} [Fintype J] [Fintype N]

def weight (a : N → ℤ) := ∑ i, (a i).natAbs
def rows (a : J → N → ℤ) (s : Finset J) :=
  span ℝ ((fun j => vec (a j)) '' (s : Set J))
def shortSpace (V : Submodule ℝ (N → ℝ)) (t : ℕ) :=
  span ℝ {x | ∃ z : N → ℤ, vec z = x ∧ x ∈ V ∧ weight z ≤ t}
def sl (o : J) := univ.erase o

/-- The rank distribution of closed integer balls defines the multiset
of successive minima, with the offset kept separate. -/
structure Profile (c : J → N → ℤ) (o : J) (m : J → ℕ) : Prop where
  independent : Module.finrank ℝ (rows c (sl o)) = (sl o).card
  minima : ∀ t, Module.finrank ℝ (shortSpace (rows c (sl o)) t) =
    ((sl o).filter fun j => m j ≤ t).card
  offset : ∃ z : N → ℤ, vec z - vec (c o) ∈ rows c (sl o) ∧ weight z = m o
  least : ∀ z : N → ℤ, vec z - vec (c o) ∈ rows c (sl o) → m o ≤ weight z

omit [Fintype J] [Fintype N] in
theorem row_mem {a : J → N → ℤ} {s : Finset J} {j} (h : j ∈ s) :
    vec (a j) ∈ rows a s := subset_span ⟨j,h,rfl⟩

omit [Fintype J] [Fintype N] in
theorem row_sub {s : Finset J} {a : J → N → ℤ} {W : Submodule ℝ (N → ℝ)}
    (h : ∀ j ∈ s, vec (a j) ∈ W) : rows a s ≤ W := by
  apply span_le.mpr
  rintro v ⟨j,hj,rfl⟩
  exact h j hj

omit [Fintype J] [Fintype N] in
theorem row_rank_le (a : J → N → ℤ) (s : Finset J) :
    Module.finrank ℝ (rows a s) ≤ s.card := by
  unfold rows
  rw [Set.image_eq_range]
  simpa only [Fintype.card_coe] using
    (finrank_range_le_card (R:=ℝ) (fun j : ↥s => vec (a j.val)))

omit [Fintype J] in
theorem select_rows (V : Submodule ℝ (N → ℝ)) (m : J → ℕ) (s : Finset J)
    (hs : ∀ t, (s.filter fun j => m j ≤ t).card ≤ Module.finrank ℝ (shortSpace V t)) :
    ∃ a : J → N → ℤ, (∀ j ∈ s, vec (a j) ∈ V ∧ weight (a j) ≤ m j) ∧
      s.card ≤ Module.finrank ℝ (rows a s) := by
  induction s using Finset.strongInductionOn
  · rename_i s ih
    by_cases hn : s.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨0,by simp,by simp⟩
    obtain ⟨j,hj,hm⟩ := exists_max_image s m hn
    let r := s.erase j
    obtain ⟨a,hb,hr⟩ := ih r (erase_ssubset hj) (fun t =>
      le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) (hs t))
    have lt : Module.finrank ℝ (rows a r) < Module.finrank ℝ (shortSpace V (m j)) := by
      have h := hs (m j)
      rw [filter_true_of_mem hm] at h
      exact lt_of_le_of_lt (row_rank_le a r) ((card_lt_card (erase_ssubset hj)).trans_le h)
    obtain ⟨z,hv,hz,hnz⟩ : ∃ z : N → ℤ, vec z ∈ V ∧ weight z ≤ m j ∧ vec z ∉ rows a r := by
      by_contra! bad
      have h : shortSpace V (m j) ≤ rows a r := by
        apply span_le.mpr
        rintro y ⟨z,rfl,hv,hz⟩
        exact bad z hv hz
      exact lt.not_ge (Submodule.finrank_mono h)
    let b := Function.update a j z
    have he (i : J) (hne : i ≠ j) : b i = a i := Function.update_of_ne hne _ _
    have hej : b j = z := Function.update_self _ _ _
    refine ⟨b,?_,?_⟩
    · intro i hi
      by_cases h : i = j
      · subst i; rw [hej]; exact ⟨hv,hz⟩
      rw [he i h]
      exact hb i (mem_erase.mpr ⟨h,hi⟩)
    have sub : rows a r < rows b s := by
      refine lt_of_le_not_ge (row_sub ?_) ?_
      · intro i hi
        obtain ⟨hne,hmem⟩ := mem_erase.mp hi
        rw [← he i hne]; exact row_mem hmem
      · intro h
        exact hnz (hej ▸ (show vec (b j) ∈ rows a r from h (row_mem hj)))
    have hlt := Submodule.finrank_lt_finrank_of_lt sub
    have hcard : r.card + 1 = s.card := card_erase_add_one hj
    omega

theorem compress {c : J → N → ℤ} {o : J} {m : J → ℕ} (prof : Profile c o m) :
    ∃ a : J → N → ℤ, (∀ j, weight (a j) ≤ m j) ∧ rows c univ ≤ rows a univ := by
  obtain ⟨b,hb,hr⟩ := select_rows (rows c (sl o)) m (sl o) (fun t => (prof.minima t).ge)
  have eq : rows b (sl o) = rows c (sl o) :=
    Submodule.eq_of_le_of_finrank_le (row_sub fun j hj => (hb j hj).1)
      (prof.independent.le.trans hr)
  obtain ⟨z,hz,hw⟩ := prof.offset
  let a := Function.update b o z
  have he (i : J) (hne : i ≠ o) : a i = b i := Function.update_of_ne hne _ _
  have ho : a o = z := Function.update_self _ _ _
  have hs : rows c (sl o) ≤ rows a univ := by
    rw [← eq]
    apply row_sub
    intro i hi
    rw [← he i (mem_erase.mp hi).1]
    exact row_mem (mem_univ i)
  refine ⟨a,?_,row_sub ?_⟩
  · intro i
    by_cases e : i = o
    · subst i; rw [ho,hw]
    rw [he i e]
    exact (hb i (mem_erase.mpr ⟨e,mem_univ _⟩)).2
  · intro i _
    by_cases e : i = o
    · subst i
      have hz' : vec z ∈ rows a univ := by rw [← ho]; exact row_mem (mem_univ o)
      simpa using (rows a univ).sub_mem hz' (hs hz)
    exact hs (row_mem (mem_erase.mpr ⟨e,mem_univ i⟩))
end Grid
