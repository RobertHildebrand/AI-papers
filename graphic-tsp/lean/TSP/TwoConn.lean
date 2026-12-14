import TSP.Chapter05.ChoiceSystem
import TSP.Chapter02.Blossom

/-! Removable pairings and the precisely scoped cited pair-splitting result. -/

namespace TSP.Chapter06

open Graph

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
  [DecidableEq V] [DecidableEq E] [DecidableEq I]

/-- Connectivity after deleting any one vertex, with the usual three-vertex minimum. -/
def IsTwoVertexConnected (G : Graph V E) : Prop :=
  3 ≤ Fintype.card V ∧ G.ConnectedOn Finset.univ ∧
    ∀ v u w : V, u ≠ v → w ≠ v →
      Relation.ReflTransGen
        (G.AdjOn (Finset.univ.filter (fun e => G.src e ≠ v ∧ G.dst e ≠ v))) u w

end TSP.Chapter06
