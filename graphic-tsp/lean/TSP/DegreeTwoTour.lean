import TSP.Cycle
import TSP.SubtourLP
import TSP.Chapter06.VertexConnectivity
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! Cycle blocks are handled by their actual all-one Eulerian tour. -/
namespace TSP.Graph
open scoped BigOperators
open Chapter06
open Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem degree_two_tour_bound (G : Graph V E) (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) (hdegree : ∀ v, G.intDegree Finset.univ v = 2)
    (C : ℝ) (hC : 1 ≤ C) :
    ∃ c : E → ℕ, G.IsTour c ∧ (tourLength c : ℝ) ≤ C * G.subtourLP := by
  obtain ⟨hc, hlen⟩ := degree_two_unit_tour G hconn hdegree
  refine ⟨fun _ => 1, hc, ?_⟩
  rw [hlen]
  exact (subtourLP_ge_card G hconn hn).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (subtourLP_nonneg G hconn))

/-- Every non-degree-two two-vertex-connected block has an admissible DFS root. -/
theorem exists_degree_three_root (G : Graph V E) (hsimple : G.IsSimple)
    (hconn : IsTwoVertexConnected G) (hnot : ¬∀ v, G.intDegree Finset.univ v = 2) :
    ∃ r : V, 3 ≤ G.intDegree Finset.univ r := by
  push_neg at hnot
  obtain ⟨r, hr⟩ := hnot
  exact ⟨r, by have h := twoVertexConnected_min_degree G hsimple hconn r; omega⟩
end TSP.Graph
