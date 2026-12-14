import WeightedPairs
namespace TSP.Charged
theorem weighted_leaf_scalar {v F g : ℝ} (hv : 0 < v) (hg : 0 ≤ g)
    (htent : v*(F+84*g) ≤ 667/10*v-415) :
    F+84*g+61/5+(41/519+1/6670)*F ≤ 4*v := by
  apply le_of_mul_le_mul_left _ hv
  nlinarith only [htent, hv, mul_nonneg hv.le hg, sq_nonneg (4*v-4368899/103800)]

end TSP.Charged

-- GainActualPairTent
section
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

theorem weighted_gain_scoredDFS_source_leaf_surplus (hx : G.SubtourFeasible x)
    (hn : 2 ≤ Fintype.card V) (hcap : ∀ e, x e ≤ 1)
    (s : (d).tree.Child) (hpos : 0 < survivingExcess d x s) :
    (415/2 : ℝ)*(survivingExcess d x s-outgoingBackMass d x s)-(704/5)+
      60*(1-x ((d).treeEdge s)-survivingExcess d x s)+
      24*(1-x ((d).treeEdge s)-survivingExcess d x s)+(61/5) + (41/519+1/6670)*Charged.weight d x s ≤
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
        24*(1-x ((d).treeEdge s)-survivingExcess d x s)+(61/5) + (41/519+1/6670)*Charged.weight d x s ≤
          4*(((d).backGroup s).card+1 : ℝ) := by
    have hv : 0 < (((d).backGroup s).card+1 : ℝ) := by positivity
    have hh := mul_le_mul_of_nonneg_left hb hv.le
    rw [mul_sub _ (667/10 : ℝ),mul_div_cancel₀ _ hv.ne'] at hh
    have hgain := Charged.weighted_leaf_scalar (F := Charged.linkValue d x s) hv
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

end

-- GainProjectedNonfrozenPairSurplus
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! Actual nonfrozen matching pairs, in the actual scored DFS and
simultaneous guarded construction, pay their source-complement weightedFee
and retain the surplus 61/5 using! their original source back count. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_scoredDFS_projected_nonfrozen_pair_leaf_surplus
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
    (i j : (d).StarIndex) (hi : i.1 ∈ C.matching) (hj : j.1 = unaryNext d i.1)
    (hnot : ¬HSourceFrozen d x z C i.1) :
    max (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R i)
      (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R i)+
    max (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R j)
      (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R j)-
      (415/2 : ℝ)*(fixedProjectionCharge d x (allFullOverrideTargets d x) i.1+
        fixedProjectionCharge d x (allFullOverrideTargets d x) j.1)+24*(1-x ((d).treeEdge i.1)-survivingExcess d x i.1)+(61/5) + (41/519+1/6670)*Charged.weight d x i.1 ≤
      4*(((d).backGroup i.1).card+1 : ℝ) := by
  have hcost := current_projected_nonfrozen_pair_cost d hs x z hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero i j hi hj hnot
  have hpos := (Finset.mem_filter.mp (C.link_subset hi)).2.2.1
  have htent := weighted_gain_scoredDFS_source_leaf_surplus G x hs hc root hx hn hcap i.1 hpos
  linarith only [hcost,htent]

end TSP.Improvements20261105

end

-- GainTwoOneBackLeafCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! A leaf with one matching pair and two distinct one-back extra
heads pays its full clipped weightedFee from actual graph budgets. The general
projected guard construction is used, including erased-positive guards. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_scoredDFS_two_one_back_leaf_cost
    (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V) (hcap : ∀ e, x e ≤ 1)
    (hm : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hroot : (d).centers rootStar = (d).tree.root)
    (Y R : E ⊕ (d).StarIndex → ℝ) (hY : FixedQConnectorValues d x hx hn hcap Y)
    (hYfeasible : Y ∈ projectedFrameworkTwo G (d).centers owner)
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
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (r : a.Component d P) (hr : (r : FlowVertex d) ≠ .inl (d).tree.root)
    (hleaf : r ∈ a.headfulLeafComponents d P) (hnotK : (r : FlowVertex d) ∉ a.KLeafRoots d P x z C)
    (hone : (a.matchingPairsAt d P x z C r).card = 1)
    (u v : (d).StarIndex) (hne : u ≠ v)
    (hextra : a.actualComponentStars d P r \ pairStarHeads d (a.matchingPairsAt d P x z C r) = {u,v})
    (huone : ((d).backGroup u.1).card = 1) (hvone : ((d).backGroup v.1).card = 1) :
    (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1) +
    (∑ i ∈ a.actualComponentStars d P r, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
      24*(2-max (componentEntryCoverage d x r) 1) ≤
        4*(∑ i ∈ a.actualComponentStars d P r, (((d).backGroup i.1).card : ℝ))+
          a.componentOwnedError d P x r := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hone
  rw [hp,Finset.sum_singleton]
  have hpmem : p ∈ a.matchingPairsAt d P x z C r := by rw [hp]; exact Finset.mem_singleton_self _
  have hpair := (Finset.mem_filter.mp (Finset.mem_filter.mp hpmem).1).2
  have hnf := a.single_matching_pair_nonfrozen d hs x z hx hn hcap hm C P hP t ht f hf hb ha hcan r p hpmem hone
  have hcost := weighted_gain_scoredDFS_projected_nonfrozen_pair_leaf_surplus G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero p.1 p.2 hpair.1 hpair.2.symm hnf
  have hgamma := (survivingExcess_bounds d hs hx hcap p.1.1).2
  have htarget : (1 : ℝ) ≤ ((d).backGroup p.2.1).card := by exact_mod_cast Finset.card_pos.mpr p.2.2
  have hj1 := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.1)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.1)
    (a.head p.1.1) (by exact_mod_cast ha.head_nonneg p.1.1)
  have hj2 := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.2)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.2)
    (a.head p.2.1) (by exact_mod_cast ha.head_nonneg p.2.1)
  have hpaircost : (41/519+1/6670)*Charged.weight d x p.1.1 + guardedNormalizedHeadCost d x z C owner rootStar R a p.1+
      guardedNormalizedHeadCost d x z C owner rootStar R a p.2+
      24*(1-x ((d).treeEdge p.1.1)-survivingExcess d x p.1.1)+(61/5 : ℝ) ≤
        4*(((d).backGroup p.1.1).card+((d).backGroup p.2.1).card : ℝ) := by
    unfold guardedNormalizedHeadCost
    linarith only [hcost,hj1,hj2,htarget]
  have hcostu := a.projected_remaining_leaf_head_nonpositive d hs x z hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero P hP t ht f hf hb ha hcan r hr hleaf hnotK
    u (hextra.symm ▸ Finset.mem_insert_self _ _)
  have hcostv := a.projected_remaining_leaf_head_nonpositive d hs x z hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero P hP t ht f hf hb ha hcan r hr hleaf hnotK
    v (hextra.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hIeq := a.sourceOtherLeafStars_eq_pair_complement d P r p.1 p.2 hpair.2.symm
  rw [← hp] at hIeq
  have hI : a.sourceOtherLeafStars d P r p.1.1 = {u,v} := hIeq.trans hextra
  have hzeroOriginal : ∀ i : (d).StarIndex, edgeSum x ((d).backGroup i.1) ≤ 1 →
      max (R (.inr i)-edgeSum x ((d).stars i)/2)
        (((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2) ≤
          -zeroQCredit d x Y i := by
    intro i hi
    apply hzero i
    have hrem := (fixedRemoval_bounds d hs hx hcap hn (allFullOverrideTargets d x)
      (allFullOverrideTargets_valid d x) i.1).1
    rw [hm i.1]
    linarith only [hi,hrem]
  have hout : a.componentOutgoingCuts d P r = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hleaf).2.1
  have heta := (fixedQIncrease_admissible d hs hx hn hcap (fixedPositiveTerminalChildren d x)
    (fixedPositiveTerminalChildren_admissible d x)).2.2.1
  have hresidual := a.two_one_back_guarded_residual d hs P hP t ht f hf hb ha hcan x z hx hn hcap hm C
    (fixedQIncrease d x (fixedPositiveTerminalChildren d x)) heta owner ho rootStar hroot
    Y R hYfeasible hrep hbacks hzeroOriginal r hr r.2 hout p.1.1 (C.link_subset hpair.1)
    (Finset.mem_filter.mp hpmem).2 u v hne hI huone hvone
    (scoredDFS_small_back_greedy G x hs hc root u.1 (by omega))
    (scoredDFS_small_back_greedy G x hs hc root v.1 (by omega)) hcostu hcostv
  have hsub : pairStarHeads d (a.matchingPairsAt d P x z C r) ⊆ a.actualComponentStars d P r := by
    simpa only [GatedDrops.matchingPairsForRoots,GatedDrops.componentStarUnion,Finset.singleton_biUnion] using
      a.matchingPairHeads_subset_starUnion d hs x z hx hn hcap hm C P hP t ht f hf hb ha hcan {(r : FlowVertex d)}
  have hJ : a.matchingPairsAt d P x z C r ⊆ fixedMatchingStarPairs d x z C := Finset.filter_subset _ _
  have hcostsum := Finset.sum_sdiff hsub (f := guardedNormalizedHeadCost d x z C owner rootStar R a)
  have hbacksum := Finset.sum_sdiff hsub (f := fun i => (((d).backGroup i.1).card : ℝ))
  have hcostpair := fixedMatchingStarPair_family_sum d x z C _ hJ (guardedNormalizedHeadCost d x z C owner rootStar R a)
  have hbackpair := fixedMatchingStarPair_family_sum d x z C _ hJ (fun i => (((d).backGroup i.1).card : ℝ))
  rw [hp,Finset.sum_singleton] at hcostpair hbackpair
  rw [← hp] at hcostpair hbackpair
  rw [hextra,Finset.sum_pair hne] at hcostsum hbacksum
  rw [huone,hvone,Nat.cast_one] at hbacksum
  linarith only [hpaircost,hresidual,hcostsum,hbacksum,hcostpair,hbackpair]

end TSP.Improvements20261105

end

-- GainTwoOneBackLeafFamilyCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! A leaf with one matching pair and two distinct one-back extra
heads pays its full clipped weightedFee from actual graph budgets. The general
projected guard construction is used, including erased-positive guards. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_scoredDFS_two_one_back_leaf_family_cost
    (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V) (hcap : ∀ e, x e ≤ 1)
    (hm : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hroot : (d).centers rootStar = (d).tree.root)
    (Y R : E ⊕ (d).StarIndex → ℝ) (hY : FixedQConnectorValues d x hx hn hcap Y)
    (hYfeasible : Y ∈ projectedFrameworkTwo G (d).centers owner)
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
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
 :
    let L := a.twoBackTwoHeadLeafRoots d P x z C
    (∑ r ∈ L, (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1)) +
    (∑ i ∈ a.componentStarUnion d P L, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
      (∑ r ∈ L, 24*(2-max (componentEntryCoverage d x r) 1)) ≤
        4*(∑ i ∈ a.componentStarUnion d P L, (((d).backGroup i.1).card : ℝ))+
          (∑ r ∈ L, a.componentOwnedError d P x r) := by
  let L := a.twoBackTwoHeadLeafRoots d P x z C
  have hlocal (r : FlowVertex d) (hr : r ∈ L) :
      (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1) +
      (∑ i ∈ a.actualComponentStars d P r, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
        24*(2-max (componentEntryCoverage d x r) 1) ≤
          4*(∑ i ∈ a.actualComponentStars d P r, (((d).backGroup i.1).card : ℝ))+
            a.componentOwnedError d P x r := by
    have hspec := Finset.mem_filter.mp hr
    obtain ⟨s,hsL,he⟩ := Finset.mem_image.mp hspec.1
    have hnotK : r ∉ a.KLeafRoots d P x z C := by
      intro hK
      exact hspec.2.2.1 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ hK)))))
    have hcard := hspec.2.2.2.2.1
    have hcount := hspec.2.2.2.2.2
    obtain ⟨u,v,hne,hI,huone,hvone⟩ : ∃ u v : (d).StarIndex, u ≠ v ∧
        a.actualComponentStars d P r \ pairStarHeads d (a.matchingPairsAt d P x z C r) = {u,v} ∧
        ((d).backGroup u.1).card=1 ∧ ((d).backGroup v.1).card=1 := by
      rcases two_back_head_shapes d _ hcount with hone | htwo
      · obtain ⟨w,hw,_⟩ := hone
        rw [hw,Finset.card_singleton] at hcard
        norm_num at hcard
      · exact htwo
    have hp := weighted_gain_scoredDFS_two_one_back_leaf_cost G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
      Y R hY hYfeasible hR hrep hbacks hloss hterminal hzero P hP t ht f hf hb a ha hcan s
      (he.symm ▸ hspec.2.1) hsL (he.symm ▸ hnotK) (he.symm ▸ hspec.2.2.2.1)
      u v hne (he.symm ▸ hI) huone hvone
    simpa only [he] using! hp
  have hsum := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  rw [a.component_star_sum d P L _,a.component_star_sum d P L _] at hsum
  dsimp only
  simp only [← Finset.mul_sum]
  linarith only [hsum]

end TSP.Improvements20261105

end

-- GainEnlargedTwoBackSingleHeadLeafCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! An actual leaf with one matching pair and one additional head with
two original backs, for either projected-zero or projected-positive mass. The graph proof leaves
its own 24-times-removed-mass conversion charge explicit. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_enlarged_scoredDFS_two_back_single_head_leaf_cost
    (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V) (hcap : ∀ e, x e ≤ 1)
    (hm : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hroot : (d).centers rootStar = (d).tree.root)
    (Y R : E ⊕ (d).StarIndex → ℝ) (hY : FixedQConnectorValues d x hx hn hcap Y)
    (hYfeasible : Y ∈ projectedFrameworkTwo G (d).centers owner)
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
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (r : a.Component d P) (hr : (r : FlowVertex d) ≠ .inl (d).tree.root)
    (hleaf : r ∈ a.headfulLeafComponents d P) (hnotK : (r : FlowVertex d) ∉ a.KLeafRoots d P x z C)
    (hone : (a.matchingPairsAt d P x z C r).card = 1)
    (w : (d).StarIndex)
    (hextra : a.actualComponentStars d P r \ pairStarHeads d (a.matchingPairsAt d P x z C r) = {w})
    (htwo : ((d).backGroup w.1).card = 2)
 :
    (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1) +
    (∑ i ∈ a.actualComponentStars d P r, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
      24*(2-componentEntryCoverage d x r) ≤
        4*(∑ i ∈ a.actualComponentStars d P r, (((d).backGroup i.1).card : ℝ))+
          a.componentOwnedError d P x r+24*fixedRemoval d x (allFullOverrideTargets d x) w.1 := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hone
  rw [hp,Finset.sum_singleton]
  have hpmem : p ∈ a.matchingPairsAt d P x z C r := by rw [hp]; exact Finset.mem_singleton_self _
  have hpair := (Finset.mem_filter.mp (Finset.mem_filter.mp hpmem).1).2
  have hnf := a.single_matching_pair_nonfrozen d hs x z hx hn hcap hm C P hP t ht f hf hb ha hcan r p hpmem hone
  have hcost := weighted_gain_scoredDFS_projected_nonfrozen_pair_leaf_surplus G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero p.1 p.2 hpair.1 hpair.2.symm hnf
  have hgamma := (survivingExcess_bounds d hs hx hcap p.1.1).2
  have htarget : (1 : ℝ) ≤ ((d).backGroup p.2.1).card := by exact_mod_cast Finset.card_pos.mpr p.2.2
  have hj1 := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.1)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.1)
    (a.head p.1.1) (by exact_mod_cast ha.head_nonneg p.1.1)
  have hj2 := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.2)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.2)
    (a.head p.2.1) (by exact_mod_cast ha.head_nonneg p.2.1)
  have hpaircost : (41/519+1/6670)*Charged.weight d x p.1.1 + guardedNormalizedHeadCost d x z C owner rootStar R a p.1+
      guardedNormalizedHeadCost d x z C owner rootStar R a p.2+
      24*(1-x ((d).treeEdge p.1.1)-survivingExcess d x p.1.1)+(61/5 : ℝ) ≤
        4*(((d).backGroup p.1.1).card+((d).backGroup p.2.1).card : ℝ) := by
    unfold guardedNormalizedHeadCost
    linarith only [hcost,hj1,hj2,htarget]
  have hrest := a.projected_remaining_leaf_head_sum_nonpositive d hs x z hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero P hP t ht f hf hb ha hcan r hr hleaf hnotK
  have hIeq := a.sourceOtherLeafStars_eq_pair_complement d P r p.1 p.2 hpair.2.symm
  rw [← hp] at hIeq
  have hw : a.sourceOtherLeafStars d P r p.1.1 = {w} := hIeq.trans hextra
  have hwcost : guardedNormalizedHeadCost d x z C owner rootStar R a w ≤ 0 := by
    rwa [← hIeq,hw,Finset.sum_singleton] at hrest
  have hout : a.componentOutgoingCuts d P r = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hleaf).2.1
  have hwmem : w ∈ a.actualComponentStars d P r \ pairStarHeads d (a.matchingPairsAt d P x z C r) := by
    rw [hextra]
    exact Finset.mem_singleton_self _
  have hwcomp := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwmem).1).2
  have hunmatched : w.1 ∉ matchingEndpoints id (unaryNext d) C.matching := by
    intro hmatch
    exact (Finset.mem_sdiff.mp hwmem).2
      (a.component_matching_endpoint d hs x z hx hn hcap hm C P hP t ht f hf hb ha hcan r w hwcomp hmatch)
  have hresidual := a.enlarged_two_back_single_head_residual d hs P hP t ht f hf hb ha hcan x z hx hn hcap hm C
    owner ho rootStar hroot Y R hYfeasible hR hrep hbacks hloss hterminal hzero
    r hr r.2 hout p.1.1 (C.link_subset hpair.1) (Finset.mem_filter.mp hpmem).2
    w hw htwo hunmatched
    (scoredDFS_small_back_greedy G x hs hc root w.1 (by omega)) hwcost
  have hpaid := two_back_pair_payment _ _ _ _ _ _ _ hpaircost hresidual
  have hsub : pairStarHeads d (a.matchingPairsAt d P x z C r) ⊆ a.actualComponentStars d P r := by
    simpa only [GatedDrops.matchingPairsForRoots,GatedDrops.componentStarUnion,Finset.singleton_biUnion] using
      a.matchingPairHeads_subset_starUnion d hs x z hx hn hcap hm C P hP t ht f hf hb ha hcan {(r : FlowVertex d)}
  have hJ : a.matchingPairsAt d P x z C r ⊆ fixedMatchingStarPairs d x z C := Finset.filter_subset _ _
  have hcostsum := Finset.sum_sdiff hsub (f := guardedNormalizedHeadCost d x z C owner rootStar R a)
  have hbacksum := Finset.sum_sdiff hsub (f := fun i => (((d).backGroup i.1).card : ℝ))
  have hcostpair := fixedMatchingStarPair_family_sum d x z C _ hJ (guardedNormalizedHeadCost d x z C owner rootStar R a)
  have hbackpair := fixedMatchingStarPair_family_sum d x z C _ hJ (fun i => (((d).backGroup i.1).card : ℝ))
  rw [hp,Finset.sum_singleton] at hcostpair hbackpair
  rw [← hp] at hcostpair hbackpair
  rw [← hIeq,hw,Finset.sum_singleton] at hcostsum hbacksum
  rw [htwo,Nat.cast_ofNat] at hbacksum
  linarith only [hpaid,hcostsum,hbacksum,hcostpair,hbackpair]

end TSP.Improvements20261105

end

-- GainEnlargedTwoBackSingleLeafFamilyCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! Actual nonfrozen matching pairs, in the actual scored DFS and
simultaneous guarded construction, pay their source-complement weightedFee
and retain the surplus 61/5 using! their original source back count. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_enlarged_scoredDFS_two_back_single_leaf_family_cost
    (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V) (hcap : ∀ e, x e ≤ 1)
    (hm : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hroot : (d).centers rootStar = (d).tree.root)
    (Y R : E ⊕ (d).StarIndex → ℝ) (hY : FixedQConnectorValues d x hx hn hcap Y)
    (hYfeasible : Y ∈ projectedFrameworkTwo G (d).centers owner)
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
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
 :
    let L := a.twoBackSingleLeafRoots d P x z C
    (∑ r ∈ L, (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1)) +
    (∑ i ∈ a.componentStarUnion d P L, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
      (∑ r ∈ L, 24*(2-componentEntryCoverage d x r)) ≤
        4*(∑ i ∈ a.componentStarUnion d P L, (((d).backGroup i.1).card : ℝ))+
          (∑ r ∈ L, a.componentOwnedError d P x r)+
          24*∑ i ∈ a.componentStarUnion d P L, fixedRemoval d x (allFullOverrideTargets d x) i.1 := by
  let L := a.twoBackSingleLeafRoots d P x z C
  have hlocal (r : FlowVertex d) (hr : r ∈ L) :
      (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1) +
      (∑ i ∈ a.actualComponentStars d P r, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
        24*(2-componentEntryCoverage d x r) ≤
          4*(∑ i ∈ a.actualComponentStars d P r, (((d).backGroup i.1).card : ℝ))+
            a.componentOwnedError d P x r+
            24*∑ i ∈ a.actualComponentStars d P r, fixedRemoval d x (allFullOverrideTargets d x) i.1 := by
    have hspec := Finset.mem_filter.mp hr
    obtain ⟨s,hsL,he⟩ := Finset.mem_image.mp hspec.1
    have hnotK : r ∉ a.KLeafRoots d P x z C := by
      intro hK
      exact hspec.2.2.1 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ hK)))))
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hspec.2.2.2.2.1
    have htwo : ((d).backGroup w.1).card = 2 := by
      have hcount := hspec.2.2.2.2.2
      rwa [hw,Finset.sum_singleton] at hcount
    have hp := weighted_gain_enlarged_scoredDFS_two_back_single_head_leaf_cost G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
      Y R hY hYfeasible hR hrep hbacks hloss hterminal hzero P hP t ht f hf hb a ha hcan s
      (he.symm ▸ hspec.2.1) hsL (he.symm ▸ hnotK) (he.symm ▸ hspec.2.2.2.1)
      w (he.symm ▸ hw) htwo
    simp only [he] at hp
    have hwmem : w ∈ a.actualComponentStars d P r := by
      have hwextra : w ∈ a.actualComponentStars d P r \ pairStarHeads d (a.matchingPairsAt d P x z C r) := by
        rw [hw]
        exact Finset.mem_singleton_self _
      exact (Finset.mem_sdiff.mp hwextra).1
    have hrem := Finset.single_le_sum
      (f := fun i : (d).StarIndex => fixedRemoval d x (allFullOverrideTargets d x) i.1)
      (fun i (_hi : i ∈ a.actualComponentStars d P r) =>
        (fixedRemoval_bounds d hs hx hcap hn _ (allFullOverrideTargets_valid d x) i.1).1) hwmem
    linarith only [hp,hrem]
  have hsum := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  rw [a.component_star_sum d P L _,a.component_star_sum d P L _,a.component_star_sum d P L _] at hsum
  dsimp only
  simp only [← Finset.mul_sum]
  linarith only [hsum]

end TSP.Improvements20261105

end

-- GainEnlargedOneExtraBackLeafCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! An actual leaf with exactly one matching pair and exactly one other
original back edge pays its entire weightedFee. Graph cuts, scored-DFS greediness,
and the real guarded points discharge every local scalar premise. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_enlarged_scoredDFS_one_extra_back_leaf_cost
    (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V) (hcap : ∀ e, x e ≤ 1)
    (hm : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hroot : (d).centers rootStar = (d).tree.root)
    (Y R : E ⊕ (d).StarIndex → ℝ) (hY : FixedQConnectorValues d x hx hn hcap Y)
    (hYfeasible : Y ∈ projectedFrameworkTwo G (d).centers owner)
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
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (r : a.Component d P) (hr : (r : FlowVertex d) ≠ .inl (d).tree.root)
    (hleaf : r ∈ a.headfulLeafComponents d P) (hnotK : (r : FlowVertex d) ∉ a.KLeafRoots d P x z C)
    (hone : (a.matchingPairsAt d P x z C r).card = 1)
    (hextra : (∑ i ∈ a.actualComponentStars d P r \ pairStarHeads d (a.matchingPairsAt d P x z C r),
      ((d).backGroup i.1).card) = 1) :
    (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1) +
    (∑ i ∈ a.actualComponentStars d P r, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
      24*(2-componentEntryCoverage d x r) ≤
        4*(∑ i ∈ a.actualComponentStars d P r, (((d).backGroup i.1).card : ℝ))+
          a.componentOwnedError d P x r := by
  have hguardOriginal : ∀ i : (d).StarIndex, edgeSum x ((d).backGroup i.1) ≤ 1 →
      max (R (.inr i)-edgeSum x ((d).stars i)/2)
        (((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2) ≤
          -zeroQCredit d x Y i := by
    intro i hi
    apply hzero i
    have hrem := (fixedRemoval_bounds d hs hx hcap hn _ (allFullOverrideTargets_valid d x) i.1).1
    rw [hm i.1]
    linarith only [hi,hrem]
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hone
  rw [hp,Finset.sum_singleton]
  have hpmem : p ∈ a.matchingPairsAt d P x z C r := by rw [hp]; exact Finset.mem_singleton_self _
  have hpair := (Finset.mem_filter.mp (Finset.mem_filter.mp hpmem).1).2
  have hnf := a.single_matching_pair_nonfrozen d hs x z hx hn hcap hm C P hP t ht f hf hb ha hcan r p hpmem hone
  have hcost := weighted_gain_scoredDFS_projected_nonfrozen_pair_leaf_surplus G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero p.1 p.2 hpair.1 hpair.2.symm hnf
  have hgamma := (survivingExcess_bounds d hs hx hcap p.1.1).2
  have htarget : (1 : ℝ) ≤ ((d).backGroup p.2.1).card := by exact_mod_cast Finset.card_pos.mpr p.2.2
  have hj1 := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.1)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.1)
    (a.head p.1.1) (by exact_mod_cast ha.head_nonneg p.1.1)
  have hj2 := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.2)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.2)
    (a.head p.2.1) (by exact_mod_cast ha.head_nonneg p.2.1)
  have hpaircost : (41/519+1/6670)*Charged.weight d x p.1.1 + guardedNormalizedHeadCost d x z C owner rootStar R a p.1+
      guardedNormalizedHeadCost d x z C owner rootStar R a p.2+
      24*(1-x ((d).treeEdge p.1.1)-survivingExcess d x p.1.1)+(61/5 : ℝ) ≤
        4*(((d).backGroup p.1.1).card+((d).backGroup p.2.1).card : ℝ) := by
    unfold guardedNormalizedHeadCost
    linarith only [hcost,hj1,hj2,htarget]
  have hrest := a.projected_remaining_leaf_head_sum_nonpositive d hs x z hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero P hP t ht f hf hb ha hcan r hr hleaf hnotK
  have hIeq := a.sourceOtherLeafStars_eq_pair_complement d P r p.1 p.2 hpair.2.symm
  rw [← hp] at hIeq
  have hIcount : (∑ i ∈ a.sourceOtherLeafStars d P r p.1.1, ((d).backGroup i.1).card) = 1 := by
    rwa [hIeq]
  obtain ⟨w,hw,hcw,_⟩ := a.one_extra_back_star d P r p.1.1 hIcount
  have hwcost : guardedNormalizedHeadCost d x z C owner rootStar R a w ≤ 0 := by
    rwa [← hIeq,hw,Finset.sum_singleton] at hrest
  have hout : a.componentOutgoingCuts d P r = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hleaf).2.1
  have heta := (fixedQIncrease_admissible d hs hx hn hcap (fixedPositiveTerminalChildren d x)
    (fixedPositiveTerminalChildren_admissible d x)).2.2.1
  have hresidual := a.one_extra_back_residual d hs P hP t ht f hf hb ha hcan x z hx hn hcap hm C
    (fixedQIncrease d x (fixedPositiveTerminalChildren d x)) heta owner ho rootStar hroot
    Y R hYfeasible hrep hbacks hguardOriginal r hr r.2 hout p.1.1 (C.link_subset hpair.1)
    (Finset.mem_filter.mp hpmem).2 w hw hcw
    (scoredDFS_small_back_greedy G x hs hc root w.1 (by omega)) hwcost
  have hpaid := one_extra_pair_payment _ _ _ _ _ _ hpaircost hresidual
  have hsub : pairStarHeads d (a.matchingPairsAt d P x z C r) ⊆ a.actualComponentStars d P r := by
    simpa only [GatedDrops.matchingPairsForRoots,GatedDrops.componentStarUnion,Finset.singleton_biUnion] using
      a.matchingPairHeads_subset_starUnion d hs x z hx hn hcap hm C P hP t ht f hf hb ha hcan {(r : FlowVertex d)}
  have hJ : a.matchingPairsAt d P x z C r ⊆ fixedMatchingStarPairs d x z C := Finset.filter_subset _ _
  have hcostsum := Finset.sum_sdiff hsub (f := guardedNormalizedHeadCost d x z C owner rootStar R a)
  have hbacksum := Finset.sum_sdiff hsub (f := fun i => (((d).backGroup i.1).card : ℝ))
  have hcostpair := fixedMatchingStarPair_family_sum d x z C _ hJ (guardedNormalizedHeadCost d x z C owner rootStar R a)
  have hbackpair := fixedMatchingStarPair_family_sum d x z C _ hJ (fun i => (((d).backGroup i.1).card : ℝ))
  rw [hp,Finset.sum_singleton] at hcostpair hbackpair
  rw [← hp] at hcostpair hbackpair
  rw [← hIeq,hw,Finset.sum_singleton] at hcostsum hbacksum
  rw [hcw,Nat.cast_one] at hbacksum
  linarith only [hpaid,hcostsum,hbacksum,hcostpair,hbackpair]

end TSP.Improvements20261105

end

-- GainEnlargedOneExtraBackLeafFamilyCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! Actual nonfrozen matching pairs, in the actual scored DFS and
simultaneous guarded construction, pay their source-complement weightedFee
and retain the surplus 61/5 using! their original source back count. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_enlarged_scoredDFS_one_extra_back_leaf_family_cost
    (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V) (hcap : ∀ e, x e ≤ 1)
    (hm : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hroot : (d).centers rootStar = (d).tree.root)
    (Y R : E ⊕ (d).StarIndex → ℝ) (hY : FixedQConnectorValues d x hx hn hcap Y)
    (hYfeasible : Y ∈ projectedFrameworkTwo G (d).centers owner)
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
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
 :
    let L := a.oneExtraBackLeafRoots d P x z C
    (∑ r ∈ L, (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1)) +
    (∑ i ∈ a.componentStarUnion d P L, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
      (∑ r ∈ L, 24*(2-componentEntryCoverage d x r)) ≤
        4*(∑ i ∈ a.componentStarUnion d P L, (((d).backGroup i.1).card : ℝ))+
          ∑ r ∈ L, a.componentOwnedError d P x r := by
  let L := a.oneExtraBackLeafRoots d P x z C
  have hlocal (r : FlowVertex d) (hr : r ∈ L) :
      (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1) +
      (∑ i ∈ a.actualComponentStars d P r, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
        24*(2-componentEntryCoverage d x r) ≤
          4*(∑ i ∈ a.actualComponentStars d P r, (((d).backGroup i.1).card : ℝ))+
            a.componentOwnedError d P x r := by
    have hspec := Finset.mem_filter.mp hr
    obtain ⟨s,hsL,he⟩ := Finset.mem_image.mp hspec.1
    have hnotK : r ∉ a.KLeafRoots d P x z C := by
      intro hK
      exact hspec.2.2.1 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hK))))
    have hp := weighted_gain_enlarged_scoredDFS_one_extra_back_leaf_cost G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
      Y R hY hYfeasible hR hrep hbacks hloss hterminal hzero P hP t ht f hf hb a ha hcan s
      (he.symm ▸ hspec.2.1) hsL (he.symm ▸ hnotK) (he.symm ▸ hspec.2.2.2.1) (he.symm ▸ hspec.2.2.2.2)
    simp only [he] at hp
    linarith only [hp]
  have hsum := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  rw [a.component_star_sum d P L _,a.component_star_sum d P L _] at hsum
  dsimp only
  simp only [← Finset.mul_sum]
  linarith only [hsum]

end TSP.Improvements20261105

end

-- GainProjectedSolePairLeafCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! Actual nonfrozen matching pairs, in the actual scored DFS and
simultaneous guarded construction, pay their source-complement weightedFee
and retain the surplus 61/5 using! their original source back count. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_scoredDFS_projected_sole_pair_leaf_cost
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
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (r : a.Component d P) (hr : (r : FlowVertex d) ≠ .inl (d).tree.root)
    (hleaf : r ∈ a.headfulLeafComponents d P)
    (hone : (a.matchingPairsAt d P x z C r).card = 1)
    (hsole : a.actualComponentStars d P r ⊆ pairStarHeads d (a.matchingPairsAt d P x z C r)) :
    (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1) +
    (∑ i ∈ a.actualComponentStars d P r, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
      24*(2-componentEntryCoverage d x r)+(61/5 : ℝ) ≤
        4*∑ i ∈ a.actualComponentStars d P r, (((d).backGroup i.1).card : ℝ) := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hone
  rw [hp,Finset.sum_singleton]
  have hpmem : p ∈ a.matchingPairsAt d P x z C r := by rw [hp]; exact Finset.mem_singleton_self _
  have hpair := (Finset.mem_filter.mp (Finset.mem_filter.mp hpmem).1).2
  have hnf := a.single_matching_pair_nonfrozen d hs x z hx hn hcap hm C P hP t ht f hf hb ha hcan r p hpmem hone
  have hcost := weighted_gain_scoredDFS_projected_nonfrozen_pair_leaf_surplus G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero p.1 p.2 hpair.1 hpair.2.symm hnf
  have htarget : (1 : ℝ) ≤ ((d).backGroup p.2.1).card := by exact_mod_cast Finset.card_pos.mpr p.2.2
  have hj1 := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.1)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.1)
    (a.head p.1.1) (by exact_mod_cast ha.head_nonneg p.1.1)
  have hj2 := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.2)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.2)
    (a.head p.2.1) (by exact_mod_cast ha.head_nonneg p.2.1)
  have hout : a.componentOutgoingCuts d P r = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hleaf).2.1
  have hheads : ∀ i ∈ a.actualComponentStars d P r, i.1 = p.1.1 ∨ i.1 = unaryNext d p.1.1 := by
    intro i hi
    have hh := hsole hi
    simp only [hp,pairStarHeads,Finset.image_singleton,Finset.mem_union,Finset.mem_singleton] at hh
    rcases hh with hfirst | hsecond
    · exact Or.inl (congrArg Subtype.val hfirst)
    · exact Or.inr ((congrArg Subtype.val hsecond).trans hpair.2.symm)
  have hcoverage := a.sole_pair_leaf_coverage d hs x hx P r hr r.2 hout p.1.1
    (C.link_subset hpair.1) (Finset.mem_filter.mp hpmem).2 hheads
  have hsub : pairStarHeads d (a.matchingPairsAt d P x z C r) ⊆ a.actualComponentStars d P r := by
    simpa only [GatedDrops.matchingPairsForRoots,GatedDrops.componentStarUnion,Finset.singleton_biUnion] using
      a.matchingPairHeads_subset_starUnion d hs x z hx hn hcap hm C P hP t ht f hf hb ha hcan {(r : FlowVertex d)}
  have hactual := Finset.Subset.antisymm hsole hsub
  have hJ : a.matchingPairsAt d P x z C r ⊆ fixedMatchingStarPairs d x z C := Finset.filter_subset _ _
  have hcostpair := fixedMatchingStarPair_family_sum d x z C _ hJ (guardedNormalizedHeadCost d x z C owner rootStar R a)
  have hbackpair := fixedMatchingStarPair_family_sum d x z C _ hJ (fun i => (((d).backGroup i.1).card : ℝ))
  rw [hp,Finset.sum_singleton] at hcostpair hbackpair
  rw [← hp,← hactual] at hcostpair hbackpair
  unfold guardedNormalizedHeadCost at hcostpair ⊢
  linarith only [hcost,hj1,hj2,htarget,hcoverage,hcostpair,hbackpair]

end TSP.Improvements20261105

end

-- GainProjectedSolePairLeafFamilyCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! Actual nonfrozen matching pairs, in the actual scored DFS and
simultaneous guarded construction, pay their source-complement weightedFee
and retain the surplus 61/5 using! their original source back count. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_scoredDFS_projected_sole_pair_leaf_family_cost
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
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
 :
    let L := a.solePairLeafRoots d P x z C
    (∑ r ∈ L, (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1)) +
    (∑ i ∈ a.componentStarUnion d P L, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
      (∑ r ∈ L, 24*(2-componentEntryCoverage d x r)) ≤
        4*∑ i ∈ a.componentStarUnion d P L, (((d).backGroup i.1).card : ℝ) := by
  let L := a.solePairLeafRoots d P x z C
  have hlocal (r : FlowVertex d) (hr : r ∈ L) :
      (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1) +
      (∑ i ∈ a.actualComponentStars d P r, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
        24*(2-componentEntryCoverage d x r) ≤
          4*∑ i ∈ a.actualComponentStars d P r, (((d).backGroup i.1).card : ℝ) := by
    have hspec := Finset.mem_filter.mp hr
    obtain ⟨s,hsL,he⟩ := Finset.mem_image.mp hspec.1
    have hp := weighted_gain_scoredDFS_projected_sole_pair_leaf_cost G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
      Y R hY hR hrep hbacks hloss hterminal hzero P hP t ht f hf hb a ha hcan s
      (he.symm ▸ hspec.2.1) hsL (he.symm ▸ hspec.2.2.2.1) (he.symm ▸ hspec.2.2.2.2)
    simp only [he] at hp
    linarith only [hp]
  have hsum := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  rw [a.component_star_sum d P L _,a.component_star_sum d P L _] at hsum
  dsimp only
  simp only [← Finset.mul_sum]
  linarith only [hsum]

end TSP.Improvements20261105

end

-- GainProjectedLargeRemainingLeafCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! Actual nonfrozen matching pairs, in the actual scored DFS and
simultaneous guarded construction, pay their source-complement weightedFee
and retain the surplus 61/5 using! their original source back count. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_scoredDFS_projected_large_single_pair_leaf_cost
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
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (r : a.Component d P) (hr : (r : FlowVertex d) ≠ .inl (d).tree.root)
    (hleaf : r ∈ a.headfulLeafComponents d P) (hnotK : (r : FlowVertex d) ∉ a.KLeafRoots d P x z C)
    (hone : (a.matchingPairsAt d P x z C r).card = 1)
    (hlarge : (3 : ℝ) ≤ ∑ i ∈ a.actualComponentStars d P r \ pairStarHeads d (a.matchingPairsAt d P x z C r),
      (((d).backGroup i.1).card : ℝ)) :
    (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1) +
    (∑ i ∈ a.actualComponentStars d P r, guardedNormalizedHeadCost d x z C owner rootStar R a i)+24 ≤
      4*∑ i ∈ a.actualComponentStars d P r, (((d).backGroup i.1).card : ℝ) := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hone
  rw [hp,Finset.sum_singleton]
  have hpmem : p ∈ a.matchingPairsAt d P x z C r := by rw [hp]; exact Finset.mem_singleton_self _
  have hpair := (Finset.mem_filter.mp (Finset.mem_filter.mp hpmem).1).2
  have hnf := a.single_matching_pair_nonfrozen d hs x z hx hn hcap hm C P hP t ht f hf hb ha hcan r p hpmem hone
  have hcost := weighted_gain_scoredDFS_projected_nonfrozen_pair_leaf_surplus G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero p.1 p.2 hpair.1 hpair.2.symm hnf
  have hgamma := (survivingExcess_bounds d hs hx hcap p.1.1).2
  have htarget : (1 : ℝ) ≤ ((d).backGroup p.2.1).card := by exact_mod_cast Finset.card_pos.mpr p.2.2
  have hj1 := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.1)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.1)
    (a.head p.1.1) (by exact_mod_cast ha.head_nonneg p.1.1)
  have hj2 := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.2)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner rootStar) R p.2)
    (a.head p.2.1) (by exact_mod_cast ha.head_nonneg p.2.1)
  have hpaircost : (41/519+1/6670)*Charged.weight d x p.1.1 + guardedNormalizedHeadCost d x z C owner rootStar R a p.1+
      guardedNormalizedHeadCost d x z C owner rootStar R a p.2+(61/5 : ℝ) ≤
        4*(((d).backGroup p.1.1).card+((d).backGroup p.2.1).card : ℝ) := by
    unfold guardedNormalizedHeadCost
    linarith only [hcost,hj1,hj2,hgamma,htarget]
  have hrest := a.projected_remaining_leaf_head_sum_nonpositive d hs x z hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero P hP t ht f hf hb ha hcan r hr hleaf hnotK
  have hsub : pairStarHeads d (a.matchingPairsAt d P x z C r) ⊆ a.actualComponentStars d P r := by
    simpa only [GatedDrops.matchingPairsForRoots,GatedDrops.componentStarUnion,Finset.singleton_biUnion] using
      a.matchingPairHeads_subset_starUnion d hs x z hx hn hcap hm C P hP t ht f hf hb ha hcan {(r : FlowVertex d)}
  have hJ : a.matchingPairsAt d P x z C r ⊆ fixedMatchingStarPairs d x z C := Finset.filter_subset _ _
  have hcostsum := Finset.sum_sdiff hsub (f := guardedNormalizedHeadCost d x z C owner rootStar R a)
  have hbacksum := Finset.sum_sdiff hsub (f := fun i => (((d).backGroup i.1).card : ℝ))
  have hcostpair := fixedMatchingStarPair_family_sum d x z C _ hJ (guardedNormalizedHeadCost d x z C owner rootStar R a)
  have hbackpair := fixedMatchingStarPair_family_sum d x z C _ hJ (fun i => (((d).backGroup i.1).card : ℝ))
  rw [hp,Finset.sum_singleton] at hcostpair hbackpair
  rw [← hp] at hcostpair hbackpair
  linarith only [hpaircost,hrest,hcostsum,hbacksum,hcostpair,hbackpair,hlarge]

theorem weighted_gain_scoredDFS_projected_large_no_pair_leaf_cost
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
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (r : a.Component d P) (hr : (r : FlowVertex d) ≠ .inl (d).tree.root)
    (hleaf : r ∈ a.headfulLeafComponents d P) (hnotK : (r : FlowVertex d) ∉ a.KLeafRoots d P x z C)
    (hno : a.matchingPairsAt d P x z C r = ∅)
    (hlarge : (6 : ℝ) ≤ ∑ i ∈ a.actualComponentStars d P r, (((d).backGroup i.1).card : ℝ)) :
    (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1) +
    (∑ i ∈ a.actualComponentStars d P r, guardedNormalizedHeadCost d x z C owner rootStar R a i)+24 ≤
      4*∑ i ∈ a.actualComponentStars d P r, (((d).backGroup i.1).card : ℝ) := by
  have hrest := a.projected_remaining_leaf_head_sum_nonpositive d hs x z hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero P hP t ht f hf hb ha hcan r hr hleaf hnotK
  simp only [hno,pairStarHeads,Finset.image_empty,Finset.union_empty,Finset.sdiff_empty] at hrest
  rw [hno,Finset.sum_empty]
  linarith only [hrest,hlarge]

end TSP.Improvements20261105

end

-- GainProjectedLargeRemainingLeafFamilyCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! Actual nonfrozen matching pairs, in the actual scored DFS and
simultaneous guarded construction, pay their source-complement weightedFee
and retain the surplus 61/5 using! their original source back count. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_scoredDFS_projected_large_remaining_leaf_family_cost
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
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
 :
    let L := a.largeRemainingLeafRoots d P x z C
    (∑ r ∈ L, (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1)) +
    (∑ i ∈ a.componentStarUnion d P L, guardedNormalizedHeadCost d x z C owner rootStar R a i)+
      24*(L.card : ℝ) ≤ 4*∑ i ∈ a.componentStarUnion d P L, (((d).backGroup i.1).card : ℝ) := by
  let L := a.largeRemainingLeafRoots d P x z C
  have hlocal (r : FlowVertex d) (hr : r ∈ L) :
      (∑ p ∈ a.matchingPairsAt d P x z C r, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1) +
      (∑ i ∈ a.actualComponentStars d P r, guardedNormalizedHeadCost d x z C owner rootStar R a i)+24 ≤
        4*∑ i ∈ a.actualComponentStars d P r, (((d).backGroup i.1).card : ℝ) := by
    have hspec := Finset.mem_filter.mp hr
    obtain ⟨s,hsL,he⟩ := Finset.mem_image.mp hspec.1
    rcases hspec.2.2.2.2.2 with hzeroPairs | honePair
    · have hp := weighted_gain_scoredDFS_projected_large_no_pair_leaf_cost G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
        Y R hY hR hrep hbacks hloss hterminal hzero P hP t ht f hf hb a ha hcan s
        (he.symm ▸ hspec.2.1) hsL (he.symm ▸ hspec.2.2.2.1) (he.symm ▸ hzeroPairs.1) (he.symm ▸ hzeroPairs.2)
      simpa only [he] using! hp
    · have hp := weighted_gain_scoredDFS_projected_large_single_pair_leaf_cost G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
        Y R hY hR hrep hbacks hloss hterminal hzero P hP t ht f hf hb a ha hcan s
        (he.symm ▸ hspec.2.1) hsL (he.symm ▸ hspec.2.2.2.1) (he.symm ▸ honePair.1) (he.symm ▸ honePair.2)
      simpa only [he] using! hp
  have hsum := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hsum
  rw [a.component_star_sum d P L _,a.component_star_sum d P L _] at hsum
  dsimp only
  change _ ≤ _ at hsum
  simp only [← Finset.mul_sum]
  linarith only [hsum]

end TSP.Improvements20261105

end

-- GainProjectedMatchingPairHalfLeaf
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! Actual nonfrozen matching pairs, in the actual scored DFS and
simultaneous guarded construction, pay their source-complement weightedFee
and retain the surplus 61/5 using! their original source back count. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_scoredDFS_projected_matching_pair_half_leaf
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
      guardedNormalizedHeadCost d x z C owner rootStar R a p.2+12 + (41/519+1/6670)*Charged.weight d x p.1.1 ≤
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
  · have hcost := weighted_gain_scoredDFS_projected_nonfrozen_pair_leaf_surplus G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
      Y R hY hR hrep hbacks hloss hterminal hzero p.1 p.2 hpair.1 hpair.2.symm hfr
    have hgamma := (survivingExcess_bounds d hs hx hcap p.1.1).2
    linarith only [hcost,hj1,hj2,hgamma,htarget]

end TSP.Improvements20261105

end

-- GainProjectedMatchingPairFamilyCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! Actual nonfrozen matching pairs, in the actual scored DFS and
simultaneous guarded construction, pay their source-complement weightedFee
and retain the surplus 61/5 using! their original source back count. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_scoredDFS_projected_matching_pair_family_cost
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
    (J : Finset ((d).StarIndex × (d).StarIndex)) (hJ : J ⊆ fixedMatchingStarPairs d x z C) :
    (∑ i ∈ pairStarHeads d J, guardedNormalizedHeadCost d x z C owner rootStar R a i)+(∑ p ∈ J, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1)+
      12*(J.card : ℝ) ≤ 4*∑ i ∈ pairStarHeads d J, (((d).backGroup i.1).card : ℝ) := by
  have hsum := Finset.sum_le_sum (fun p hp => weighted_gain_scoredDFS_projected_matching_pair_half_leaf G x z hs hc root
    hx hn hcap hm C owner ho rootStar hroot Y R hY hR hrep hbacks hloss hterminal hzero P a ha p (hJ hp))
  rw [fixedMatchingStarPair_family_sum d x z C J hJ
    (fun i => guardedNormalizedHeadCost d x z C owner rootStar R a i)]
  rw [fixedMatchingStarPair_family_sum d x z C J hJ (fun i => (((d).backGroup i.1).card : ℝ))]
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.mul_sum] at hsum ⊢
  simp only [← Finset.mul_sum] at hsum ⊢
  linarith

end TSP.Improvements20261105

end

-- GainProjectedMultiplePairLeafCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! Actual nonfrozen matching pairs, in the actual scored DFS and
simultaneous guarded construction, pay their source-complement weightedFee
and retain the surplus 61/5 using! their original source back count. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Manuscript20261020 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hc root

theorem weighted_gain_scoredDFS_projected_multiple_pair_leaf_cost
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
 :
    let L := a.multiplePairLeafRoots d P x z C
    let J := a.matchingPairsForRoots d P x z C L
    (∑ i ∈ pairStarHeads d J, guardedNormalizedHeadCost d x z C owner rootStar R a i)+(∑ p ∈ J, (41/519+1/6670 : ℝ)*Charged.weight d x p.1.1)+
      24*(L.card : ℝ) ≤ 4*∑ i ∈ pairStarHeads d J, (((d).backGroup i.1).card : ℝ) := by
  have hsum := weighted_gain_scoredDFS_projected_matching_pair_family_cost G x z hs hc root hx hn hcap hm C owner ho rootStar hroot
    Y R hY hR hrep hbacks hloss hterminal hzero P a ha
    (a.matchingPairsForRoots d P x z C (a.multiplePairLeafRoots d P x z C))
    (a.matchingPairsForRoots_subset d P x z C (a.multiplePairLeafRoots d P x z C))
  have hcard : (2 : ℝ)*(a.multiplePairLeafRoots d P x z C).card ≤
      (a.matchingPairsForRoots d P x z C (a.multiplePairLeafRoots d P x z C)).card := by
    exact_mod_cast a.multiplePairLeaf_card_bound d P x z C
  dsimp only
  linarith only [hsum,hcard]

end TSP.Improvements20261105

end
