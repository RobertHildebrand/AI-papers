import TSP.Graph
theorem Finset.exists_ne_of_one_lt_card {α : Type*} {s : Finset α}
    (h : 1 < s.card) (x : α) : ∃ y ∈ s, y ≠ x := by
  classical
  obtain ⟨y,hy,hne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({x} : Finset α)) (t := s) (by simpa)
  exact ⟨y,hy,by simpa using hne⟩
