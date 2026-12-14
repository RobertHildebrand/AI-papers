import TSP.SubtourLP
import TSP.TwoConn

/-! Cycle blocks are handled by their actual all-one Eulerian tour. -/
namespace TSP.Graph
open scoped BigOperators
open Chapter06
open Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem unit_multiplicity_degree (G : Graph V E) (v : V) :
    G.multiplicityDegree (fun _ => 1) v = G.intDegree Finset.univ v := by
  simp only [multiplicityDegree, intDegree_eq_endpoint_sum, one_mul]

theorem degree_two_unit_tour (G : Graph V E) (hconn : G.Connected)
    (hdegree : ∀ v, G.intDegree Finset.univ v = 2) :
    G.IsTour (fun _ => 1) ∧ tourLength (fun _ : E => 1) = Fintype.card V := by
  have hh := sum_intDegree G Finset.univ
  simp only [hdegree, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  have hcard : Fintype.card E = Fintype.card V := by
    norm_cast at hh
    omega
  constructor
  · refine ⟨?_, ?_⟩
    · simpa [edgeSupport, Connected] using hconn
    · intro v
      rw [unit_multiplicity_degree, hdegree]
      decide
  · simpa [tourLength] using hcard

end TSP.Graph
