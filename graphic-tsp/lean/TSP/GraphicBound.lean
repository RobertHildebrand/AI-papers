import TSP.BoxProof
import TSP.ArithmeticRate

namespace TSP.MathlibInterface
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A uniform graphic TSP bound. Only finiteness, connectivity, simplicity
and the vertex count are required. -/
theorem graphic_bound (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    72629*(tsp G:ℝ) ≤ 100643*subtourLP G - (if Fintype.card V = 2 then 56028 else 56547) ∧
    (tsp G:ℝ)/subtourLP G < 100643/72629 ∧ (100643:ℝ)/72629 < 14524/10481 := by
  obtain ⟨ha,hb,hl,hr⟩ := sharp_of_boxes Charged.boxes G hc hn
  exact ⟨ha,hb,hl.trans hr⟩

theorem graphic_bound_three (G : SimpleGraph V) (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    72629*(tsp G:ℝ) ≤ 100643*subtourLP G - 56547 := by
  simpa only [if_neg (show Fintype.card V ≠ 2 by omega)] using (graphic_bound G hc (by omega)).1
end TSP.MathlibInterface
