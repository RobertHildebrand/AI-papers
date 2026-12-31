import Equivariant.EdgeIntersections
import Equivariant.TraceFilter

namespace Equivariant

/-- Filtering all edge traces with one operator gives consistent values
at intersections: interiors identify the edge, endpoints all map to zero. -/
theorem filtered_edge_agreement (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q)
    (s : ℝ) (u : Point → ℝ) (i j k l : ℤ) (d e : EdgeDirection) (t r : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (he : edgePoint q i j d t=edgePoint q k l e r) :
    traceFilter m s (u ∘ edgePoint q i j d) t=traceFilter m s (u ∘ edgePoint q k l e) r := by
  have endpoint : ∀ t r : ℝ, t ∈ Set.Icc (0:ℝ) 1 → r ∈ Set.Icc (0:ℝ) 1 →
      (t=0 ∨ t=1) → edgePoint q i j d t=edgePoint q k l e r → (r=0 ∨ r=1) := by
    intro t r ht hr hend he
    by_contra hn
    have hstrict : r ∈ Set.Ioo (0:ℝ) 1 := by
      push_neg at hn
      exact ⟨lt_of_le_of_ne hr.1 (Ne.symm hn.1),lt_of_le_of_ne hr.2 hn.2⟩
    have h := (edge_interior_unique q hq k l i j e d r t hstrict ht he.symm).2.2.2
    rcases hend with h0 | h1
    · rw [h,h0] at hstrict
      linarith [hstrict.1]
    · rw [h,h1] at hstrict
      linarith [hstrict.2]
  by_cases h0 : t=0
  · have hrend := endpoint t r ht hr (Or.inl h0) he
    have ha := (traceFilter_regular m hm s (u ∘ edgePoint q i j d)).2.2
    have hb := (traceFilter_regular m hm s (u ∘ edgePoint q k l e)).2.2
    rcases hrend with rfl | rfl <;> simp only [h0,ha.1,hb.1,hb.2]
  by_cases h1 : t=1
  · have hrend := endpoint t r ht hr (Or.inr h1) he
    have ha := (traceFilter_regular m hm s (u ∘ edgePoint q i j d)).2.2
    have hb := (traceFilter_regular m hm s (u ∘ edgePoint q k l e)).2.2
    rcases hrend with rfl | rfl <;> simp only [h1,ha.2,hb.1,hb.2]
  · have hstrict : t ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := edge_interior_unique q hq i j k l d e t r hstrict hr he
    rfl

end Equivariant
