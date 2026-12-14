import TSP.TwoEnds
namespace TSP.Charged
open Graph Chapter05 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} {L : LaminarSystem V} {F : Finset (Finset V)} {A : Finset V}

noncomputable def slots (L : LaminarSystem V) (A : Finset V) := insert A (L.children A)
theorem slot_mem (ha : A ∈ L.family) {B} (hb : B ∈ slots L A) : B ∈ L.family := by
  rcases mem_insert.mp hb with rfl|h
  · exact ha
  · exact (L.child_spec h).1

theorem base_on_slot (ha : A ∈ L.internalNodes) (v : V)
    (hv : baseShoreFor L.root v ∈ slots L A) {D : Finset V}
    (hd : D ∈ L.family) (hne : D ≠ baseShoreFor L.root v) :
    v ∈ D ↔ A ⊆ D := by
  have ha' := mem_filter.mp ha
  by_cases hr : v = L.root
  · subst v
    have he : baseShoreFor L.root L.root = L.top := by simp [baseShoreFor,LaminarSystem.top]
    rw [he] at hv hne
    rcases mem_insert.mp hv with h|h
    · subst A
      exact iff_of_false (L.avoids _ hd) (fun h => hne (Finset.Subset.antisymm (L.subset_top hd) h))
    · exact (L.top_not_child ha'.1 h).elim
  · rw [baseShoreFor, if_neg hr] at hv hne
    rcases mem_insert.mp hv with h|h
    · have hc := ha'.2
      rw [← h, card_singleton] at hc
      omega
    · have hh := L.child_spec h
      exact ⟨fun hm => hh.2.2 D hd (Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hm,Ne.symm hne⟩),
        fun hd' => hd' ((Finset.ssubset_iff_subset_ne.mp hh.2.1).1 (mem_singleton_self v))⟩

theorem column (e : E) (D : Finset V) :
    edgeSum (fun f => if f = e then (1:ℝ) else 0) (G.cut D) =
     if e ∈ G.cut D then (1:ℝ) else 0 := by
  simp [edgeSum]

theorem row_hits (hi : Function.Injective (cutRowMap G F)) (e : E) :
    ∃ D ∈ F, e ∈ G.cut D := by
  by_contra! h
  have he : (fun f => if f = e then (1:ℝ) else 0) = (0 : E → ℝ) := by
    apply hi
    rw [map_zero]
    funext D
    change edgeSum _ (G.cut D.1) = 0
    rw [column,if_neg (h D.1 D.2)]
  simpa using congrFun he e

theorem columns_separate (hi : Function.Injective (cutRowMap G F)) {e f : E}
    (h : ∀ D ∈ F, e ∈ G.cut D ↔ f ∈ G.cut D) : e = f := by
  have he : (fun i => if i = e then (1:ℝ) else 0) = (fun i => if i = f then (1:ℝ) else 0) := by
    apply hi
    funext D
    change edgeSum _ (G.cut D.1) = edgeSum _ (G.cut D.1)
    simp only [column, h D.1 D.2]
  by_contra hn
  simpa [hn] using congrFun he e

/-- Two leaf slots at one node cannot be separated by any other family row. -/
theorem only_slots (ha : A ∈ L.internalNodes)
    {B C : Finset V} (hb : B ∈ slots L A) (hc : C ∈ slots L A)
    (hbc : B ≠ C) (hB : ∃ v, baseShoreFor L.root v = B) (hC : ∃ v, baseShoreFor L.root v = C)
    {e : E} (heb : e ∈ G.cut B) (hec : e ∈ G.cut C)
    {D} (hd : D ∈ L.family) (hed : e ∈ G.cut D) : D = B ∨ D = C := by
  obtain ⟨v,rfl⟩ := hB
  obtain ⟨w,rfl⟩ := hC
  have hn : v ≠ w := by rintro rfl; exact hbc rfl
  rw [baseShoreFor_cut] at heb hec
  by_contra! h
  have heq := (base_on_slot ha v hb hd h.1).trans (base_on_slot ha w hc hd h.2).symm
  simp only [Graph.cut,mem_filter,mem_univ,true_and,mem_singleton] at heb hec hed
  grind

/-- Every cut edge of one slot also crosses another incident slot. -/
theorem other_slot (ha : A ∈ L.internalNodes) {B} (hb : B ∈ slots L A)
    {e : E} (he : e ∈ G.cut B) : ∃ C ∈ slots L A, C ≠ B ∧ e ∈ G.cut C := by
  obtain ⟨hf,hcard⟩ := mem_filter.mp ha
  have step (u v : V) (hu : u ∈ B) (hv : v ∉ B) :
      ∃ C ∈ slots L A, C ≠ B ∧ ((u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C)) := by
    rcases mem_insert.mp hb with rfl | h
    · obtain ⟨C,hC,huc⟩ := L.exists_child_containing hf hcard hu
      have hs := Finset.ssubset_iff_subset_ne.mp (L.child_spec hC).2.1
      exact ⟨C,mem_insert_of_mem hC,hs.2,Or.inl ⟨huc, fun hc => hv (hs.1 hc)⟩⟩
    · have hs := Finset.ssubset_iff_subset_ne.mp (L.child_spec h).2.1
      by_cases hV : v ∈ A
      · obtain ⟨C,hC,hvc⟩ := L.exists_child_containing hf hcard hV
        have hn : C ≠ B := by rintro rfl; contradiction
        exact ⟨C,mem_insert_of_mem hC,hn,Or.inr ⟨hvc, fun hc =>
          Finset.disjoint_left.mp (L.children_disjoint hC h hn) hc hu⟩⟩
      · exact ⟨A,mem_insert_self _ _, Ne.symm hs.2,Or.inl ⟨hs.1 hu,hV⟩⟩
  rcases (mem_filter.mp he).2 with h|h
  · obtain ⟨C,hc,hn,hcut⟩ := step _ _ h.1 h.2
    exact ⟨C,hc,hn,mem_filter.mpr ⟨mem_univ _,hcut⟩⟩
  · obtain ⟨C,hc,hn,hcut⟩ := step _ _ h.1 h.2
    exact ⟨C,hc,hn,mem_filter.mpr ⟨mem_univ _,hcut.symm⟩⟩
end TSP.Charged
