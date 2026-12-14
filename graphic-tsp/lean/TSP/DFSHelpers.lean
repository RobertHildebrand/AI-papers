import TSP.Chapter05.DFSData
namespace TSP
open Graph Chapter05
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
theorem mem_singleton_cut_iff_incident (G : Graph V E) (hloop : ∀ e, G.src e ≠ G.dst e)
    (v : V) (e : E) : e ∈ G.cut {v} ↔ G.incident v e := by
  have hn := hloop e
  simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, incident]
  constructor
  · rintro (h | h)
    · exact Or.inl h.1
    · exact Or.inr h.1
  · rintro (hs | ht)
    · exact Or.inl ⟨hs, fun ht => hn (hs.trans ht.symm)⟩
    · exact Or.inr ⟨ht, fun hs => hn (hs.trans ht.symm)⟩

variable {G : Graph V E} (d : DFSData G)
theorem Chapter07.incident_lower (e : E) : G.incident (d.lower e) e := by
  rcases d.oriented e with h | h
  · exact Or.inr h.2
  · exact Or.inl h.1

theorem Chapter05.DFSData.child_card : Fintype.card d.tree.Child + 1 = Fintype.card V := by
  classical
  have h : Fintype.card {v : V // v ≠ d.tree.root} =
      (Finset.univ.erase d.tree.root).card := by
    exact Fintype.card_of_subtype (Finset.univ.erase d.tree.root) (fun v => by simp [eq_comm])
  change Fintype.card {v : V // v ≠ d.tree.root} + 1 = _
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨d.tree.root⟩
  omega

end TSP
