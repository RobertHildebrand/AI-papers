import TSP.GainProjectedNonfrozenPairSurplus
import TSP.Improvements20261105.ProjectedNonfrozenPairSurplus
import TSP.Improvements20261105.ProjectedFrozenPairCost
import TSP.Improvements20261105.MatchingStarPairOwners
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! Actual nonfrozen matching pairs, in the actual scored DFS and
simultaneous guarded construction, pay their source-complement fee
and retain the surplus 61/5 using! their original source back count. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem gain_scoredDFS_projected_matching_pair_half_leaf
    (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V) (hcap : ∀ e, x e ≤ 1)
    (hm : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hroot : (d).centers rootStar = (d).tree.root)
    (Y R : E ⊕ (d).StarIndex → ℝ) (hY : FixedQConnectorValues d x hx hn hcap Y)
    (hR : FixedQConnectorValues d x hx hn hcap R)
    (hrep : ∀ c, Y (.inl ((d).treeEdge c)) = x ((d).treeEdge c)/2+
      fixedQIncrease d x (fixedPositiveTerminalChildren d x) c)
    (hbacks : ∀ e ∈ (d).backEdges, Y (.inl e) = 1-x e/2)
    (hloss : ∀ i, edgeSum Y (starRepresentatives (d).stars i)-edgeSum R (starRepresentatives (d).stars i) ≤
      (15/44 : ℝ)*(if i ∈ projectedZeroTerminalHeads d z then projectedZeroGuardCapacity d x z Y i else 0)+
      2*(if i ∈ fixedPositiveTerminalHeads d x then (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1 else 0))
    (hterminal : ∀ i ∈ fixedPositiveTerminalHeads d x,
      ((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2 ≤
        -x ((d).treeEdge i.1)-preliminaryQIncrease d x i.1)
    (hzero : ∀ i : (d).StarIndex, edgeSum z ((d).backGroup i.1) ≤ 1 →
      max (R (.inr i)-edgeSum x ((d).stars i)/2)
        (((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2) ≤
          -zeroQCredit d x Y i)
    (P : GatePlan d) (a : GatedDrops d) (ha : a.Admissible d P)
    (p : (d).StarIndex × (d).StarIndex) (hp : p ∈ fixedMatchingStarPairs d x z C) :
    guardedNormalizedHeadCost d x z C owner rootStar R a p.1+
      guardedNormalizedHeadCost d x z C owner rootStar R a p.2+12 + (41/519)*Charged.weight d x p.1.1 ≤
      4*((d).backGroup p.1.1).card+4*((d).backGroup p.2.1).card := by
  have hpair := (Finset.mem_filter.mp hp).2
  have hpos := (Finset.mem_filter.mp (C.link_subset hpair.1)).2.2.1
  have hcount := surviving_positive_two_backs d x hx hn hcap p.1.1 hpos
  have hcountR : (2 : ℝ) ≤ ((d).backGroup p.1.1).card := by exact_mod_cast hcount
  have htarget : (1 : ℝ) ≤ ((d).backGroup p.2.1).card := by
    exact_mod_cast Finset.card_pos.mpr p.2.2
  have hj1 := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.1)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.1)
    (a.head p.1.1) (by exact_mod_cast ha.head_nonneg p.1.1)
  have hj2 := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.2)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.2)
    (a.head p.2.1) (by exact_mod_cast ha.head_nonneg p.2.1)
  unfold guardedNormalizedHeadCost
  by_cases hfr : HSourceFrozen d x z C p.1.1
  · have hzeroW : Charged.weight d x p.1.1 = 0 := by
      unfold Charged.weight Charged.linkValue Charged.priceP Charged.priceQ
      apply max_eq_right
      obtain ⟨v,hh,hparent,_⟩ := hfr
      have hv := surviving_incoming_complement d hs x hx _ v hparent hpos
      have ho' : 0 ≤ outgoingBackMass d x p.1.1 := Finset.sum_nonneg fun e _ => hx.1 e
      linarith only [hv,(Finset.mem_filter.mp hh).2,hx.1 ((d).treeEdge p.1.1),ho']
    rw [hzeroW]
    have hcost := current_projected_frozen_pair_cost d hs x z hx hn hcap hm C owner ho rootStar hroot
      Y R hY hR hrep hbacks hloss hterminal hzero p.1 p.2 hpair.1 hpair.2.symm hfr
    linarith only [hcost,hj1,hj2,hcountR,htarget]
  · have hcost := gain_scoredDFS_projected_nonfrozen_pair_leaf_surplus G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
      Y R hY hR hrep hbacks hloss hterminal hzero p.1 p.2 hpair.1 hpair.2.symm hfr
    have hgamma := (survivingExcess_bounds d hs hx hcap p.1.1).2
    linarith only [hcost,hj1,hj2,hgamma,htarget]

end TSP.Improvements20261105
