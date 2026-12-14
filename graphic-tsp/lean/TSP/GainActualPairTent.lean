import TSP.LeafGain
import TSP.Improvements20261105.PairSourcePacking
import TSP.Improvements20261105.PairLeafTent
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! The all-count pair surplus is derived from the actual scored DFS.
Both choice branches are covered; no abstract packing premise is left. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem gain_scoredDFS_source_leaf_surplus (hx : G.SubtourFeasible x)
    (hn : 2 ≤ Fintype.card V) (hcap : ∀ e, x e ≤ 1)
    (s : (d).tree.Child) (hpos : 0 < survivingExcess d x s) :
    (415/2 : ℝ)*(survivingExcess d x s-outgoingBackMass d x s)-(704/5)+
      60*(1-x ((d).treeEdge s)-survivingExcess d x s)+
      24*(1-x ((d).treeEdge s)-survivingExcess d x s)+(61/5) + (41/519)*Charged.weight d x s ≤
      4*(((d).backGroup s).card+1 : ℝ) := by
  have hcount := surviving_positive_two_backs d x hx hn hcap s hpos
  have ht : (2 : ℝ) ≤ ((d).backGroup s).card := by exact_mod_cast hcount
  have hcapE := (survivingExcess_bounds d hs hx hcap s).2
  have ho : 0 ≤ outgoingBackMass d x s := Finset.sum_nonneg (fun e _ => hx.1 e)
  have hpref := current_pair_prefix ((d).backGroup s).card
  have hgoal (hb : (415/2 : ℝ)*(survivingExcess d x s-outgoingBackMass d x s) -704/5+
        84*(1-x ((d).treeEdge s)-survivingExcess d x s) ≤ 667/10-415/(((d).backGroup s).card+1 : ℝ)) :
      (415/2 : ℝ)*(survivingExcess d x s-outgoingBackMass d x s)-(704/5)+
        60*(1-x ((d).treeEdge s)-survivingExcess d x s)+
        24*(1-x ((d).treeEdge s)-survivingExcess d x s)+(61/5) + (41/519)*Charged.weight d x s ≤
          4*(((d).backGroup s).card+1 : ℝ) := by
    have hv : 0 < (((d).backGroup s).card+1 : ℝ) := by positivity
    have hh := mul_le_mul_of_nonneg_left hb hv.le
    rw [mul_sub _ (667/10 : ℝ),mul_div_cancel₀ _ hv.ne'] at hh
    have hgain := Charged.leaf_scalar (F := Charged.linkValue d x s) hv
      (sub_nonneg.mpr hcapE) (by
        unfold Charged.linkValue Charged.priceP Charged.priceQ
        linarith only [hh])
    unfold Charged.weight Charged.linkValue Charged.priceP Charged.priceQ
    unfold Charged.linkValue Charged.priceP Charged.priceQ at hgain
    rcases max_choice ((415/2 : ℝ)*survivingExcess d x s - 704/5 - (415/2)*outgoingBackMass d x s) 0 with h|h
    · rw [h]; linarith only [hgain]
    · rw [h]; linarith only [hpref,hb]
  apply hgoal
  by_cases hscored : ScoredStar d x s
  · have hpack := scoredDFS_surviving_source_pack G x hs hc root hx hn hcap s hpos hscored
    have hlam := ScoredParameters.coefficient_bounds ((d).backGroup s).card
    have htent := current_scored_pair_tent ((d).backGroup s).card (x ((d).treeEdge s))
      (survivingExcess d x s) (outgoingBackMass d x s)
      (ScoredParameters.coefficient ((d).backGroup s).card) ht ho hlam.1.le hlam.2.le hpack hcapE
    linarith only [htent,hpref]
  · have hgreedy := scoredDFS_not_scored_greedy G x hs hc root s hscored
    have hpack := survivingExcess_back_bound d x hx hn s hpos (x ((d).treeEdge s)) hgreedy
    have htent := current_pair_tent ((d).backGroup s).card (x ((d).treeEdge s))
      (survivingExcess d x s) ht hpack hcapE
    linarith only [htent,hpref,ho]

end TSP.Improvements20261105
