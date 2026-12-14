import RefineLeaf

-- GainCanonicalProjectedAllLeafCost
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! The single-extra-head/two-back family is removed from the actual
global ledger. Every entry cut and original back budget is allocated
once. Geometric and erased-mass charges retain their explicit owners. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
section
variable {G : Graph V E} (dd : DFSData G)
noncomputable def weightedLeafFee (x z : E → ℝ) (C : ProjectedCoverWitness dd x z (415/2) (704/5))
    (P : GatePlan dd) (a : GatedDrops dd) : ℝ :=
  (∑ p ∈ a.matchingPairsForRoots dd P x z C (a.multiplePairLeafRoots dd P x z C),
      (41/519+1/6670 : ℝ)*Charged.weight dd x p.1.1) +
  (∑ r ∈ a.largeRemainingLeafRoots dd P x z C,
    ∑ p ∈ a.matchingPairsAt dd P x z C r, (41/519+1/6670 : ℝ)*Charged.weight dd x p.1.1) +
  (∑ r ∈ a.solePairLeafRoots dd P x z C,
    ∑ p ∈ a.matchingPairsAt dd P x z C r, (41/519+1/6670 : ℝ)*Charged.weight dd x p.1.1) +
  (∑ r ∈ a.oneExtraBackLeafRoots dd P x z C,
    ∑ p ∈ a.matchingPairsAt dd P x z C r, (41/519+1/6670 : ℝ)*Charged.weight dd x p.1.1) +
  (∑ r ∈ a.twoBackSingleLeafRoots dd P x z C,
    ∑ p ∈ a.matchingPairsAt dd P x z C r, (41/519+1/6670 : ℝ)*Charged.weight dd x p.1.1) +
  (∑ r ∈ a.twoBackTwoHeadLeafRoots dd P x z C,
    ∑ p ∈ a.matchingPairsAt dd P x z C r, (41/519+1/6670 : ℝ)*Charged.weight dd x p.1.1)
end
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hconnected : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hconnected root

theorem weighted_gain_canonical_projected_all_leaf_elimination (hc : IsTwoVertexConnected G)
    (x₀ : E → ℝ) (hx₀ : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpositive : ∀ e, 0 < x₀ e)
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hz : ∀ e, 0 ≤ z e) (hzx : ∀ e, z e ≤ x e)
    (S : Finset (d).tree.Child) (hscore : ScoreComparisons d x S)
    (T : Finset (d).tree.Child) (hTS : T ⊆ S)
    (hT : ∀ s ∈ T, 2 ≤ (a.componentHeads d P (a.headComponent d P s)).card)
    (b : (d).tree.Child → ℝ) (hbcap : ∀ s, b s ≤ 1)
    (hbout : ∀ s, P.kind s = .outsideGate → b s ≤ outsideBackMass d P (fun e => x e.1) s)
    (q : (d).tree.Child → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hpack : ∀ s, edgeSum z ((d).backGroup s) ≤ 2 - q s)
    (hsmall : ∀ s, ((d).backGroup s).card ≤ 3 → ∀ e ∈ (d).backGroup s, z e ≤ q s)
    (hn : 2 ≤ Fintype.card V)
    (hprojection : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hrootStar : (d).centers rootStar = (d).tree.root)
    (R : E ⊕ (d).StarIndex → ℝ)
    (Q : E ⊕ (d).StarIndex → ℝ) (hQ : Q ∈ projectedFrameworkTwo G (d).centers owner)
    (hrep : ∀ c, Q (.inl ((d).treeEdge c)) = x ((d).treeEdge c)/2+fixedQIncrease d x (fixedPositiveTerminalChildren d x) c)
    (hbacks : ∀ e ∈ (d).backEdges, Q (.inl e) = 1-x e/2)
    (m : (d).StarIndex → ℝ) (hm0 : ∀ i ∈ fixedZeroTerminalHeads d x, 0 ≤ m i)
    (hm : ∀ i ∈ fixedZeroTerminalHeads d x, (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
      max (x ((d).treeEdge i.1)-zeroGuardCapacity d x Q i) 0) 0 ≤ m i)
    (hmprojected : ∀ i ∈ projectedZeroTerminalHeads d z,
      (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
        max (x ((d).treeEdge i.1)-projectedZeroGuardCapacity d x z Q i) 0) 0 ≤ m i)
    (hguarded : ∀ i : (d).StarIndex, edgeSum z ((d).backGroup i.1) ≤ 1 →
      max (R (.inr i)-edgeSum x ((d).stars i)/2)
        (((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2) ≤
          -zeroQCredit d x Q i)
    (hconn : FixedQConnectorValues d x hx hn hcap R)
    (hloss : ∀ i, edgeSum Q (starRepresentatives (d).stars i)-edgeSum R (starRepresentatives (d).stars i) ≤
      (15/44 : ℝ)*(if i ∈ projectedZeroTerminalHeads d z then projectedZeroGuardCapacity d x z Q i else 0)+
      2*(if i ∈ fixedPositiveTerminalHeads d x then (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1 else 0))
    (hmpositive : ∀ i ∈ fixedPositiveTerminalHeads d x,
      m i = (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1)
    (hconnectors : ∀ i : (d).StarIndex, R (.inr i) = Q (.inr i))
    (hterminal : ∀ i ∈ fixedPositiveTerminalHeads d x,
      ((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2 ≤
        -x ((d).treeEdge i.1)-preliminaryQIncrease d x i.1) :
    let L := a.paidLeafRoots d P x
    let J := a.paidLeafHeads d P x
    let KJ := pairStarHeads d (a.KLeafPairs d P x z C)
    let ML := a.multiplePairLeafRoots d P x z C
    let MJ := pairStarHeads d (a.matchingPairsForRoots d P x z C ML)
    let LL := a.largeRemainingLeafRoots d P x z C
    let LJ := a.componentStarUnion d P LL
    let SL := a.solePairLeafRoots d P x z C
    let SJ := a.componentStarUnion d P SL
    let EL := a.oneExtraBackLeafRoots d P x z C
    let EJ := a.componentStarUnion d P EL
    let BL := a.twoBackSingleLeafRoots d P x z C
    let BJ := a.componentStarUnion d P BL
    let DL := a.twoBackTwoHeadLeafRoots d P x z C
    let DJ := a.componentStarUnion d P DL
    let NL := a.noPairLeafRoots d P x z C
    let NJ := a.componentStarUnion d P NL
    let U := projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x
    let J0 := a.componentStarUnion d P (a.zeroLeafRoots d P x)
    let cost := guardedNormalizedHeadCost d x z C owner rootStar R a
    48*a.value d P (fun _ => 0)+(∑ i : (d).StarIndex, cost i)-
      (704/5 : ℝ)*(∑ i ∈ U, m i) ≤
      (∑ s ∈ a.selectedHeads d,
        (24*(edgeSum z ((d).backGroup s)-gatedFreeBase d s)+refinedIncidenceCharge d x z S T s-
          24*accountedCoupon d P b s+24*couponResidual d P (fun e => x e.1) b s))+
      24*((a.headfulLeafComponents d P).card-L.card-(a.KLeafRoots d P x z C).card-ML.card-LL.card-SL.card-EL.card-BL.card-DL.card-NL.card-1-(a.selectedRootHeads d).card)-
      (162/19)*(∑ r ∈ a.internalComponents d P, (a.incidenceEdgeCount d P z S r : ℝ))+
      72*(∑ s ∈ a.selectedHeads d, ownProjectionLoss d x z s)+
      (24+20720/519)*(edgeSum x Finset.univ-Fintype.card V) - cutSaving d x z a S T - weightedLeafFee d x z C P a-12*Chapter11.totalOverage d x+
      (4*∑ i ∈ KJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ MJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ LJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ SJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ EJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ BJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ DJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ NJ, (((d).backGroup i.1).card : ℝ))+
      (48*∑ i ∈ NJ, fixedRemoval d x (allFullOverrideTargets d x) i.1)+
      (24*∑ i ∈ BJ, fixedRemoval d x (allFullOverrideTargets d x) i.1)+
      (∑ i ∈ Finset.univ \ ((((((((J ∪ KJ) ∪ MJ) ∪ LJ) ∪ SJ) ∪ EJ) ∪ BJ) ∪ DJ) ∪ NJ), cost i)-
      (704/5 : ℝ)*(∑ i ∈ U \ (a.paidLeafGuardHeads d P x ∪ NJ.filter (fun i => i ∈ U)), m i)+
      (∑ r ∈ (((a.zeroLeafRoots d P x ∪ EL) ∪ BL) ∪ DL) ∪ NL, a.componentOwnedError d P x r) := by
  let J := a.paidLeafHeads d P x
  let KJ := pairStarHeads d (a.KLeafPairs d P x z C)
  let ML := a.multiplePairLeafRoots d P x z C
  let MJ := pairStarHeads d (a.matchingPairsForRoots d P x z C ML)
  let LL := a.largeRemainingLeafRoots d P x z C
  let LJ := a.componentStarUnion d P LL
  let SL := a.solePairLeafRoots d P x z C
  let SJ := a.componentStarUnion d P SL
  let EL := a.oneExtraBackLeafRoots d P x z C
  let EJ := a.componentStarUnion d P EL
  let BL := a.twoBackSingleLeafRoots d P x z C
  let BJ := a.componentStarUnion d P BL
  let DL := a.twoBackTwoHeadLeafRoots d P x z C
  let DJ := a.componentStarUnion d P DL
  let NL := a.noPairLeafRoots d P x z C
  let NJ := a.componentStarUnion d P NL
  let U := projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x
  let J0 := a.componentStarUnion d P (a.zeroLeafRoots d P x)
  let cost := guardedNormalizedHeadCost d x z C owner rootStar R a
  let SW := a.componentEntryCuts d P SL
  let EW := a.componentEntryCuts d P EL
  let BW := a.componentEntryCuts d P BL
  let DW := a.componentEntryCuts d P DL
  let NW := a.componentEntryCuts d P NL
  let W := ((((a.paidLeafCuts d P x ∪ SW) ∪ EW) ∪ BW) ∪ DW) ∪ NW
  have hW : W ⊆ a.trueCuts d P := Finset.union_subset
    (Finset.union_subset
    (Finset.union_subset
      (Finset.union_subset
        (Finset.union_subset (a.paidLeafCuts_subset d P x) (a.componentEntryCuts_subset d P SL))
        (a.componentEntryCuts_subset d P EL))
      (a.componentEntryCuts_subset d P BL))
    (a.componentEntryCuts_subset d P DL)) (a.componentEntryCuts_subset d P NL)
  have hentry := a.solePairLeafRoots_entry d P x z C
  have hcutdis := a.solePairLeafCuts_disjoint_paid d P x z C
  have hentryE := a.oneExtraBackLeafRoots_entry d P x z C
  have hcutdisE : Disjoint EW (a.paidLeafCuts d P x ∪ SW) := Finset.disjoint_union_right.mpr
    ⟨a.oneExtraBackLeafCuts_disjoint_paid d P x z C,a.oneExtraBackLeafCuts_disjoint_sole d P x z C⟩
  have hentryB := a.twoBackSingleLeafRoots_entry d P x z C
  have hcutdisB : Disjoint BW ((a.paidLeafCuts d P x ∪ SW) ∪ EW) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨a.twoBackSingleLeafCuts_disjoint_paid d P x z C,
      a.twoBackSingleLeafCuts_disjoint_sole d P x z C⟩,a.twoBackSingleLeafCuts_disjoint_one_extra d P x z C⟩
  have hentryD := a.twoBackTwoHeadLeafRoots_entry d P x z C
  have hcutdisD : Disjoint DW (((a.paidLeafCuts d P x ∪ SW) ∪ EW) ∪ BW) :=
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨a.twoBackTwoHeadLeafCuts_disjoint_paid d P x z C,
        a.twoBackTwoHeadLeafCuts_disjoint_sole d P x z C⟩,
        a.twoBackTwoHeadLeafCuts_disjoint_one_extra d P x z C⟩,
        a.twoBackTwoHeadLeafCuts_disjoint_single d P x z C⟩
  have hentryN := a.noPairLeafRoots_entry d P x z C
  have hcutdisN : Disjoint NW ((((a.paidLeafCuts d P x ∪ SW) ∪ EW) ∪ BW) ∪ DW) :=
    a.noPairLeafCuts_disjoint_prior d P x z C
  have hledger := gain_canonical_clipped_leaf_coupon_cost_ledger d hs hc x₀ hx₀ hpositive P hP t ht f hf hb a ha hcan
    x z hx hcap hz hzx S hscore T hTS hT b hbcap hbout W hW q hq hpack hsmall
  dsimp only [W,SW,EW,BW,DW,NW,SL,EL,BL,DL,NL] at hledger
  rw [Finset.sum_union hcutdisN.symm,Finset.card_union_of_disjoint hcutdisN.symm,
    Finset.sum_union hcutdisD.symm,Finset.card_union_of_disjoint hcutdisD.symm,
    Finset.sum_union hcutdisB.symm,Finset.card_union_of_disjoint hcutdisB.symm,
    Finset.sum_union hcutdisE.symm,Finset.card_union_of_disjoint hcutdisE.symm,
    Finset.sum_union hcutdis.symm,Finset.card_union_of_disjoint hcutdis.symm,
    a.paidLeafCuts_sum d P x (fun r => 24*(2-max (componentEntryCoverage d x r) 1)),
    a.componentEntryCuts_sum d P _ hentry (fun r => 24*(2-max (componentEntryCoverage d x r) 1)),
    a.componentEntryCuts_sum d P _ hentryE (fun r => 24*(2-max (componentEntryCoverage d x r) 1)),
    a.componentEntryCuts_sum d P _ hentryB (fun r => 24*(2-max (componentEntryCoverage d x r) 1)),
    a.componentEntryCuts_sum d P _ hentryD (fun r => 24*(2-max (componentEntryCoverage d x r) 1)),
    a.componentEntryCuts_sum d P _ hentryN (fun r => 24*(2-max (componentEntryCoverage d x r) 1)),
    a.paidLeafCuts_card d P x,a.componentEntryCuts_card d P _ hentry,
    a.componentEntryCuts_card d P _ hentryE,a.componentEntryCuts_card d P _ hentryB,a.componentEntryCuts_card d P _ hentryD,a.componentEntryCuts_card d P _ hentryN] at hledger
  simp only [Nat.cast_add] at hledger
  have hbase : FixedQConnectorValues d x hx hn hcap Q := by
    constructor
    · intro i
      exact (hconnectors i.1).symm.trans (hconn.1 i)
    · intro i hi
      rw [← hconnectors i]
      exact hconn.2 i hi
  have hpaid := a.projected_current_paid_leaf_cost d hs P hP t ht f hf hb ha hcan x z hx hn hcap
    hprojection C owner ho rootStar hrootStar R Q hQ hrep hbacks m hm0 hm hguarded hconn hloss hmpositive
  have hK := scoredDFS_projected_K_leaf_family_cost G x z hs hconnected root hx hn hcap hprojection C
    owner ho rootStar hrootStar R hconn Q hrep hbacks hloss hterminal P a ha
  have hM := weighted_gain_scoredDFS_projected_multiple_pair_leaf_cost G x z hs hconnected root hx hn hcap hprojection C
    owner ho rootStar hrootStar Q R hbase hconn hrep hbacks hloss hterminal hguarded P a ha
  have hL := weighted_gain_scoredDFS_projected_large_remaining_leaf_family_cost G x z hs hconnected root hx hn hcap hprojection C
    owner ho rootStar hrootStar Q R hbase hconn hrep hbacks hloss hterminal hguarded P hP t ht f hf hb a ha hcan
  have hS := weighted_gain_scoredDFS_projected_sole_pair_leaf_family_cost G x z hs hconnected root hx hn hcap hprojection C
    owner ho rootStar hrootStar Q R hbase hconn hrep hbacks hloss hterminal hguarded P hP t ht f hf hb a ha hcan
  have hE := weighted_gain_enlarged_scoredDFS_one_extra_back_leaf_family_cost G x z hs hconnected root hx hn hcap hprojection C
    owner ho rootStar hrootStar Q R hbase hQ hconn hrep hbacks hloss hterminal hguarded P hP t ht f hf hb a ha hcan
  have hB := weighted_gain_enlarged_scoredDFS_two_back_single_leaf_family_cost G x z hs hconnected root hx hn hcap hprojection C
    owner ho rootStar hrootStar Q R hbase hQ hconn hrep hbacks hloss hterminal hguarded P hP t ht f hf hb a ha hcan
  have hD := weighted_gain_scoredDFS_two_one_back_leaf_family_cost G x z hs hconnected root hx hn hcap hprojection C
    owner ho rootStar hrootStar Q R hbase hQ hconn hrep hbacks hloss hterminal hguarded P hP t ht f hf hb a ha hcan
  have hN := scoredDFS_no_pair_leaf_family_cost G x z hs hconnected root hx hn hcap hprojection C
    owner ho rootStar hrootStar Q R hbase hconn hrep hbacks hloss hterminal hguarded P hP t ht f hf hb a ha hcan
    m hmprojected hmpositive
  have hdK : Disjoint KJ J := a.KLeafHeads_disjoint_paid d hs x z hx hn hcap hprojection C P hP t ht f hf hb ha hcan
  have hdM : Disjoint MJ (J ∪ KJ) := a.multiplePairHeads_disjoint_prior d hs x z hx hn hcap hprojection C P hP t ht f hf hb ha hcan
  have hdL : Disjoint LJ ((J ∪ KJ) ∪ MJ) := a.largeRemainingLeafHeads_disjoint d hs x z hx hn hcap hprojection C P hP t ht f hf hb ha hcan
  have hdS : Disjoint SJ (((J ∪ KJ) ∪ MJ) ∪ LJ) := a.solePairLeafHeads_disjoint d hs x z hx hn hcap hprojection C P hP t ht f hf hb ha hcan
  have hdE : Disjoint EJ ((((J ∪ KJ) ∪ MJ) ∪ LJ) ∪ SJ) := a.oneExtraBackLeafHeads_disjoint d hs x z hx hn hcap hprojection C P hP t ht f hf hb ha hcan
  have hdB : Disjoint BJ (((((J ∪ KJ) ∪ MJ) ∪ LJ) ∪ SJ) ∪ EJ) := a.twoBackSingleLeafHeads_disjoint d hs x z hx hn hcap hprojection C P hP t ht f hf hb ha hcan
  have hdD : Disjoint DJ ((((((J ∪ KJ) ∪ MJ) ∪ LJ) ∪ SJ) ∪ EJ) ∪ BJ) :=
    Finset.disjoint_union_right.mpr
      ⟨a.twoBackTwoHeadLeafHeads_disjoint_prior d hs x z hx hn hcap hprojection C P hP t ht f hf hb ha hcan,
        a.componentStarUnion_disjoint d P _ _ (a.twoBackTwoHeadLeafRoots_disjoint_single d P x z C)⟩
  have hdN : Disjoint NJ (((((((J ∪ KJ) ∪ MJ) ∪ LJ) ∪ SJ) ∪ EJ) ∪ BJ) ∪ DJ) :=
    a.noPairLeafHeads_disjoint_prior d hs x z hx hn hcap hprojection C P hP t ht f hf hb ha hcan
  have hsum := Finset.sum_sdiff (Finset.subset_univ ((((((((J ∪ KJ) ∪ MJ) ∪ LJ) ∪ SJ) ∪ EJ) ∪ BJ) ∪ DJ) ∪ NJ)) (f := cost)
  rw [Finset.sum_union hdN.symm,Finset.sum_union hdD.symm,Finset.sum_union hdB.symm,Finset.sum_union hdE.symm,Finset.sum_union hdS.symm,Finset.sum_union hdL.symm,Finset.sum_union hdM.symm,Finset.sum_union hdK.symm] at hsum
  have hmass := a.projected_guard_mass_no_pair_partition d P x z hx hn hzx C m
  dsimp only at hmass
  have herrors := a.all_leaf_error_identity d P x z C
  dsimp only [J,KJ,ML,MJ,LL,LJ,SL,SJ,EL,EJ,BL,BJ,DL,DJ,NL,NJ,U,J0,cost] at hsum
  dsimp only at hM hL hS hE hB hD hN ⊢
  have hclip (F : Finset (FlowVertex d)) :
      (∑ r ∈ F, 24*(2-max (componentEntryCoverage d x r) 1)) ≤
        ∑ r ∈ F, 24*(2-componentEntryCoverage d x r) := by
    apply Finset.sum_le_sum
    intro r hr
    have hh := le_max_left (componentEntryCoverage d x r) (1 : ℝ)
    linarith only [hh]
  have hclipPaid := hclip (a.paidLeafRoots d P x)
  have hclipS := hclip (a.solePairLeafRoots d P x z C)
  have hclipE := hclip (a.oneExtraBackLeafRoots d P x z C)
  have hclipB := hclip (a.twoBackSingleLeafRoots d P x z C)
  unfold weightedLeafFee
  linarith only [hledger,hpaid,hK,hM,hL,hS,hE,hB,hD,hN,hsum,hmass,herrors,
    hclipPaid,hclipS,hclipE,hclipB]

end TSP.Improvements20261105

end

-- GainCanonicalProjectedAllLeafSharedBudget
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! The single-extra-head/two-back family is removed from the actual
global ledger. Every entry cut and original back budget is allocated
once. Geometric and erased-mass charges retain their explicit owners. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hconnected : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hconnected root

theorem weighted_gain_canonical_projected_all_leaf_shared_budget (hc : IsTwoVertexConnected G)
    (x₀ : E → ℝ) (hx₀ : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpositive : ∀ e, 0 < x₀ e)
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hz : ∀ e, 0 ≤ z e) (hzx : ∀ e, z e ≤ x e)
    (S : Finset (d).tree.Child) (hscore : ScoreComparisons d x S)
    (T : Finset (d).tree.Child) (hTS : T ⊆ S)
    (hT : ∀ s ∈ T, 2 ≤ (a.componentHeads d P (a.headComponent d P s)).card)
    (b : (d).tree.Child → ℝ) (hbcap : ∀ s, b s ≤ 1)
    (hbout : ∀ s, P.kind s = .outsideGate → b s ≤ outsideBackMass d P (fun e => x e.1) s)
    (q : (d).tree.Child → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hpack : ∀ s, edgeSum z ((d).backGroup s) ≤ 2 - q s)
    (hsmall : ∀ s, ((d).backGroup s).card ≤ 3 → ∀ e ∈ (d).backGroup s, z e ≤ q s)
    (hn : 2 ≤ Fintype.card V)
    (hprojection : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hrootStar : (d).centers rootStar = (d).tree.root)
    (R : E ⊕ (d).StarIndex → ℝ)
    (Q : E ⊕ (d).StarIndex → ℝ) (hQ : Q ∈ projectedFrameworkTwo G (d).centers owner)
    (hrep : ∀ c, Q (.inl ((d).treeEdge c)) = x ((d).treeEdge c)/2+fixedQIncrease d x (fixedPositiveTerminalChildren d x) c)
    (hbacks : ∀ e ∈ (d).backEdges, Q (.inl e) = 1-x e/2)
    (m : (d).StarIndex → ℝ) (hm0 : ∀ i ∈ fixedZeroTerminalHeads d x, 0 ≤ m i)
    (hm : ∀ i ∈ fixedZeroTerminalHeads d x, (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
      max (x ((d).treeEdge i.1)-zeroGuardCapacity d x Q i) 0) 0 ≤ m i)
    (hmprojected : ∀ i ∈ projectedZeroTerminalHeads d z,
      (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
        max (x ((d).treeEdge i.1)-projectedZeroGuardCapacity d x z Q i) 0) 0 ≤ m i)
    (hguarded : ∀ i : (d).StarIndex, edgeSum z ((d).backGroup i.1) ≤ 1 →
      max (R (.inr i)-edgeSum x ((d).stars i)/2)
        (((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2) ≤
          -zeroQCredit d x Q i)
    (hconn : FixedQConnectorValues d x hx hn hcap R)
    (hloss : ∀ i, edgeSum Q (starRepresentatives (d).stars i)-edgeSum R (starRepresentatives (d).stars i) ≤
      (15/44 : ℝ)*(if i ∈ projectedZeroTerminalHeads d z then projectedZeroGuardCapacity d x z Q i else 0)+
      2*(if i ∈ fixedPositiveTerminalHeads d x then (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1 else 0))
    (hmpositive : ∀ i ∈ fixedPositiveTerminalHeads d x,
      m i = (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1)
    (hconnectors : ∀ i : (d).StarIndex, R (.inr i) = Q (.inr i))
    (hterminal : ∀ i ∈ fixedPositiveTerminalHeads d x,
      ((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2 ≤
        -x ((d).treeEdge i.1)-preliminaryQIncrease d x i.1) :
    let L := a.paidLeafRoots d P x
    let J := a.paidLeafHeads d P x
    let KJ := pairStarHeads d (a.KLeafPairs d P x z C)
    let ML := a.multiplePairLeafRoots d P x z C
    let MJ := pairStarHeads d (a.matchingPairsForRoots d P x z C ML)
    let LL := a.largeRemainingLeafRoots d P x z C
    let LJ := a.componentStarUnion d P LL
    let SL := a.solePairLeafRoots d P x z C
    let SJ := a.componentStarUnion d P SL
    let EL := a.oneExtraBackLeafRoots d P x z C
    let EJ := a.componentStarUnion d P EL
    let BL := a.twoBackSingleLeafRoots d P x z C
    let BJ := a.componentStarUnion d P BL
    let DL := a.twoBackTwoHeadLeafRoots d P x z C
    let DJ := a.componentStarUnion d P DL
    let NL := a.noPairLeafRoots d P x z C
    let NJ := a.componentStarUnion d P NL
    let U := projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x
    let J0 := a.componentStarUnion d P (a.zeroLeafRoots d P x)
    let cost := guardedNormalizedHeadCost d x z C owner rootStar R a
    48*a.value d P (fun _ => 0)+(∑ i : (d).StarIndex, cost i)-
      (704/5 : ℝ)*(∑ i ∈ U, m i) ≤
      (∑ s ∈ a.selectedHeads d,
        (24*(edgeSum z ((d).backGroup s)-gatedFreeBase d s)+refinedIncidenceCharge d x z S T s-
          24*accountedCoupon d P b s+24*couponResidual d P (fun e => x e.1) b s))+
      24*((a.headfulLeafComponents d P).card-L.card-(a.KLeafRoots d P x z C).card-ML.card-LL.card-SL.card-EL.card-BL.card-DL.card-NL.card-1-(a.selectedRootHeads d).card)-
      (162/19)*(∑ r ∈ a.internalComponents d P, (a.incidenceEdgeCount d P z S r : ℝ))+
      (216+20720/519)*(edgeSum x Finset.univ-Fintype.card V) - cutSaving d x z a S T - weightedLeafFee d x z C P a-12*Chapter11.totalOverage d x+
      (4*∑ i ∈ KJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ MJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ LJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ SJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ EJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ BJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ DJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ NJ, (((d).backGroup i.1).card : ℝ))+
      (∑ i ∈ Finset.univ \ ((((((((J ∪ KJ) ∪ MJ) ∪ LJ) ∪ SJ) ∪ EJ) ∪ BJ) ∪ DJ) ∪ NJ), cost i)-
      (704/5 : ℝ)*(∑ i ∈ U \ (a.paidLeafGuardHeads d P x ∪ NJ.filter (fun i => i ∈ U)), m i) := by
  have hledger := weighted_gain_canonical_projected_all_leaf_elimination G x z hs hconnected root hc
    x₀ hx₀ hpositive P hP t ht f hf hb a ha hcan hx hcap hz hzx S hscore T hTS hT
    b hbcap hbout q hq hpack hsmall hn hprojection C owner ho rootStar hrootStar R Q hQ
    hrep hbacks m hm0 hm hmprojected hguarded hconn hloss hmpositive hconnectors hterminal
  have hprojectionBudget := a.selected_all_leaf_projection_reserve d hs hc P hP t ht f hf hb ha hcan
    x z hx hn hcap hprojection C
  have hgeometric := a.all_leaf_error_bound d hs P x z hx hn C
  dsimp only at hledger ⊢
  linarith only [hledger,hprojectionBudget,hgeometric]

end TSP.Improvements20261105

end

-- GainCanonicalNoUnpaidLeafBudget
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! The single-extra-head/two-back family is removed from the actual
global ledger. Every entry cut and original back budget is allocated
once. Geometric and erased-mass charges retain their explicit owners. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hconnected : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hconnected root

theorem weighted_gain_canonical_no_unpaid_leaf_budget (hc : IsTwoVertexConnected G)
    (x₀ : E → ℝ) (hx₀ : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpositive : ∀ e, 0 < x₀ e)
    (P : GatePlan d) (hP : P.RespectsTree d) (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hz : ∀ e, 0 ≤ z e) (hzx : ∀ e, z e ≤ x e)
    (S : Finset (d).tree.Child) (hscore : ScoreComparisons d x S)
    (T : Finset (d).tree.Child) (hTS : T ⊆ S)
    (hT : ∀ s ∈ T, 2 ≤ (a.componentHeads d P (a.headComponent d P s)).card)
    (b : (d).tree.Child → ℝ) (hbcap : ∀ s, b s ≤ 1)
    (hbout : ∀ s, P.kind s = .outsideGate → b s ≤ outsideBackMass d P (fun e => x e.1) s)
    (q : (d).tree.Child → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hpack : ∀ s, edgeSum z ((d).backGroup s) ≤ 2 - q s)
    (hsmall : ∀ s, ((d).backGroup s).card ≤ 3 → ∀ e ∈ (d).backGroup s, z e ≤ q s)
    (hn : 2 ≤ Fintype.card V)
    (hprojection : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hrootStar : (d).centers rootStar = (d).tree.root)
    (R : E ⊕ (d).StarIndex → ℝ)
    (Q : E ⊕ (d).StarIndex → ℝ) (hQ : Q ∈ projectedFrameworkTwo G (d).centers owner)
    (hrep : ∀ c, Q (.inl ((d).treeEdge c)) = x ((d).treeEdge c)/2+fixedQIncrease d x (fixedPositiveTerminalChildren d x) c)
    (hbacks : ∀ e ∈ (d).backEdges, Q (.inl e) = 1-x e/2)
    (m : (d).StarIndex → ℝ) (hm0 : ∀ i ∈ fixedZeroTerminalHeads d x, 0 ≤ m i)
    (hm : ∀ i ∈ fixedZeroTerminalHeads d x, (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
      max (x ((d).treeEdge i.1)-zeroGuardCapacity d x Q i) 0) 0 ≤ m i)
    (hmprojected : ∀ i ∈ projectedZeroTerminalHeads d z,
      (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
        max (x ((d).treeEdge i.1)-projectedZeroGuardCapacity d x z Q i) 0) 0 ≤ m i)
    (hguarded : ∀ i : (d).StarIndex, edgeSum z ((d).backGroup i.1) ≤ 1 →
      max (R (.inr i)-edgeSum x ((d).stars i)/2)
        (((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2) ≤
          -zeroQCredit d x Q i)
    (hconn : FixedQConnectorValues d x hx hn hcap R)
    (hloss : ∀ i, edgeSum Q (starRepresentatives (d).stars i)-edgeSum R (starRepresentatives (d).stars i) ≤
      (15/44 : ℝ)*(if i ∈ projectedZeroTerminalHeads d z then projectedZeroGuardCapacity d x z Q i else 0)+
      2*(if i ∈ fixedPositiveTerminalHeads d x then (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1 else 0))
    (hmpositive : ∀ i ∈ fixedPositiveTerminalHeads d x,
      m i = (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1)
    (hconnectors : ∀ i : (d).StarIndex, R (.inr i) = Q (.inr i))
    (hterminal : ∀ i ∈ fixedPositiveTerminalHeads d x,
      ((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2 ≤
        -x ((d).treeEdge i.1)-preliminaryQIncrease d x i.1) :
    let L := a.paidLeafRoots d P x
    let J := a.paidLeafHeads d P x
    let KJ := pairStarHeads d (a.KLeafPairs d P x z C)
    let ML := a.multiplePairLeafRoots d P x z C
    let MJ := pairStarHeads d (a.matchingPairsForRoots d P x z C ML)
    let LL := a.largeRemainingLeafRoots d P x z C
    let LJ := a.componentStarUnion d P LL
    let SL := a.solePairLeafRoots d P x z C
    let SJ := a.componentStarUnion d P SL
    let EL := a.oneExtraBackLeafRoots d P x z C
    let EJ := a.componentStarUnion d P EL
    let BL := a.twoBackSingleLeafRoots d P x z C
    let BJ := a.componentStarUnion d P BL
    let DL := a.twoBackTwoHeadLeafRoots d P x z C
    let DJ := a.componentStarUnion d P DL
    let NL := a.noPairLeafRoots d P x z C
    let NJ := a.componentStarUnion d P NL
    let U := projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x
    let J0 := a.componentStarUnion d P (a.zeroLeafRoots d P x)
    let cost := guardedNormalizedHeadCost d x z C owner rootStar R a
    48*a.value d P (fun _ => 0)+(∑ i : (d).StarIndex, cost i)-
      (704/5 : ℝ)*(∑ i ∈ U, m i) ≤
      (∑ s ∈ a.selectedHeads d,
        (24*(edgeSum z ((d).backGroup s)-gatedFreeBase d s)+refinedIncidenceCharge d x z S T s-
          24*accountedCoupon d P b s+24*couponResidual d P (fun e => x e.1) b s))+
      (-24*((a.selectedRootHeads d).card : ℝ))-
      (162/19)*(∑ r ∈ a.internalComponents d P, (a.incidenceEdgeCount d P z S r : ℝ))+
      (216+20720/519)*(edgeSum x Finset.univ-Fintype.card V) - cutSaving d x z a S T - weightedLeafFee d x z C P a-12*Chapter11.totalOverage d x+
      (4*∑ i ∈ KJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ MJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ LJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ SJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ EJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ BJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ DJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ NJ, (((d).backGroup i.1).card : ℝ))+
      (∑ i ∈ Finset.univ \ ((((((((J ∪ KJ) ∪ MJ) ∪ LJ) ∪ SJ) ∪ EJ) ∪ BJ) ∪ DJ) ∪ NJ), cost i)-
      (704/5 : ℝ)*(∑ i ∈ U \ (a.paidLeafGuardHeads d P x ∪ NJ.filter (fun i => i ∈ U)), m i) := by
  have hledger := weighted_gain_canonical_projected_all_leaf_shared_budget G x z hs hconnected root hc
    x₀ hx₀ hpositive P hP t ht f hf hb a ha hcan hx hcap hz hzx S hscore T hTS hT
    b hbcap hbout q hq hpack hsmall hn hprojection C owner ho rootStar hrootStar R Q hQ
    hrep hbacks m hm0 hm hmprojected hguarded hconn hloss hmpositive hconnectors hterminal
  have hcount := a.all_leaf_count_bound d P x z C
  have hcountR : ((a.headfulLeafComponents d P).card : ℝ) ≤
      (a.paidLeafRoots d P x).card+(a.KLeafRoots d P x z C).card+
      (a.multiplePairLeafRoots d P x z C).card+(a.largeRemainingLeafRoots d P x z C).card+
      (a.solePairLeafRoots d P x z C).card+(a.oneExtraBackLeafRoots d P x z C).card+
      (a.twoBackSingleLeafRoots d P x z C).card+(a.twoBackTwoHeadLeafRoots d P x z C).card+
      (a.noPairLeafRoots d P x z C).card+1 := by exact_mod_cast hcount
  dsimp only at hledger ⊢
  linarith only [hledger,hcountR]

end TSP.Improvements20261105

end

-- GainCanonicalActualSelectedLeafBudget
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! The actual fixed gates, critical rule, packing and coupons are
substituted in the leaf ledger. The remaining sum is exactly the local
selected-head cost used by the subsequent role estimates. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hconnected : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hconnected root

theorem weighted_gain_canonical_actual_selected_leaf_budget (eligible : Finset (d).tree.Child) (hc : IsTwoVertexConnected G)
    (x₀ : E → ℝ) (hx₀ : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpositive : ∀ e, 0 < x₀ e)
    (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d (fixedGatePlan d x)) f)
    (hb : RealFlowBounds (gatedLower d (fixedGatePlan d x)) (gatedAugmentedUpper d (fixedGatePlan d x) t) f)
    (a : GatedDrops d) (ha : a.Admissible d (fixedGatePlan d x)) (hcan : CanonicalGatedFor d (fixedGatePlan d x) t f (a.potential d (fixedGatePlan d x)))
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hz : ∀ e, 0 ≤ z e) (hzx : ∀ e, z e ≤ x e)
    (heligible : ∀ s ∈ eligible, ScoredStar d x s)
    (T : Finset (d).tree.Child) (hTS : T ⊆ (fixedCriticalHeads d x z eligible))
    (hT : ∀ s ∈ T, 2 ≤ (a.componentHeads d (fixedGatePlan d x) (a.headComponent d (fixedGatePlan d x) s)).card)
    (hn : 2 ≤ Fintype.card V)
    (hprojection : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hrootStar : (d).centers rootStar = (d).tree.root)
    (R : E ⊕ (d).StarIndex → ℝ)
    (Q : E ⊕ (d).StarIndex → ℝ) (hQ : Q ∈ projectedFrameworkTwo G (d).centers owner)
    (hrep : ∀ c, Q (.inl ((d).treeEdge c)) = x ((d).treeEdge c)/2+fixedQIncrease d x (fixedPositiveTerminalChildren d x) c)
    (hbacks : ∀ e ∈ (d).backEdges, Q (.inl e) = 1-x e/2)
    (m : (d).StarIndex → ℝ) (hm0 : ∀ i ∈ fixedZeroTerminalHeads d x, 0 ≤ m i)
    (hm : ∀ i ∈ fixedZeroTerminalHeads d x, (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
      max (x ((d).treeEdge i.1)-zeroGuardCapacity d x Q i) 0) 0 ≤ m i)
    (hmprojected : ∀ i ∈ projectedZeroTerminalHeads d z,
      (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
        max (x ((d).treeEdge i.1)-projectedZeroGuardCapacity d x z Q i) 0) 0 ≤ m i)
    (hguarded : ∀ i : (d).StarIndex, edgeSum z ((d).backGroup i.1) ≤ 1 →
      max (R (.inr i)-edgeSum x ((d).stars i)/2)
        (((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2) ≤
          -zeroQCredit d x Q i)
    (hconn : FixedQConnectorValues d x hx hn hcap R)
    (hloss : ∀ i, edgeSum Q (starRepresentatives (d).stars i)-edgeSum R (starRepresentatives (d).stars i) ≤
      (15/44 : ℝ)*(if i ∈ projectedZeroTerminalHeads d z then projectedZeroGuardCapacity d x z Q i else 0)+
      2*(if i ∈ fixedPositiveTerminalHeads d x then (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1 else 0))
    (hmpositive : ∀ i ∈ fixedPositiveTerminalHeads d x,
      m i = (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1)
    (hconnectors : ∀ i : (d).StarIndex, R (.inr i) = Q (.inr i))
    (hterminal : ∀ i ∈ fixedPositiveTerminalHeads d x,
      ((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2 ≤
        -x ((d).treeEdge i.1)-preliminaryQIncrease d x i.1) :
    let L := a.paidLeafRoots d (fixedGatePlan d x) x
    let J := a.paidLeafHeads d (fixedGatePlan d x) x
    let KJ := pairStarHeads d (a.KLeafPairs d (fixedGatePlan d x) x z C)
    let ML := a.multiplePairLeafRoots d (fixedGatePlan d x) x z C
    let MJ := pairStarHeads d (a.matchingPairsForRoots d (fixedGatePlan d x) x z C ML)
    let LL := a.largeRemainingLeafRoots d (fixedGatePlan d x) x z C
    let LJ := a.componentStarUnion d (fixedGatePlan d x) LL
    let SL := a.solePairLeafRoots d (fixedGatePlan d x) x z C
    let SJ := a.componentStarUnion d (fixedGatePlan d x) SL
    let EL := a.oneExtraBackLeafRoots d (fixedGatePlan d x) x z C
    let EJ := a.componentStarUnion d (fixedGatePlan d x) EL
    let BL := a.twoBackSingleLeafRoots d (fixedGatePlan d x) x z C
    let BJ := a.componentStarUnion d (fixedGatePlan d x) BL
    let DL := a.twoBackTwoHeadLeafRoots d (fixedGatePlan d x) x z C
    let DJ := a.componentStarUnion d (fixedGatePlan d x) DL
    let NL := a.noPairLeafRoots d (fixedGatePlan d x) x z C
    let NJ := a.componentStarUnion d (fixedGatePlan d x) NL
    let U := projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x
    let J0 := a.componentStarUnion d (fixedGatePlan d x) (a.zeroLeafRoots d (fixedGatePlan d x) x)
    let cost := guardedNormalizedHeadCost d x z C owner rootStar R a
    48*a.value d (fixedGatePlan d x) (fun _ => 0)+(∑ i : (d).StarIndex, cost i)-
      (704/5 : ℝ)*(∑ i ∈ U, m i) ≤
      (-24*((a.selectedRootHeads d).card : ℝ))-
      (162/19)*(∑ r ∈ a.internalComponents d (fixedGatePlan d x), (a.incidenceEdgeCount d (fixedGatePlan d x) z (fixedCriticalHeads d x z eligible) r : ℝ))+
      (216+20720/519)*(edgeSum x Finset.univ-Fintype.card V) - cutSaving d x z a (fixedCriticalHeads d x z eligible) T - weightedLeafFee d x z C (fixedGatePlan d x) a-12*Chapter11.totalOverage d x+
      (4*∑ i ∈ KJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ MJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ LJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ SJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ EJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ BJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ DJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ NJ, (((d).backGroup i.1).card : ℝ))+
      (∑ i ∈ Finset.univ \ a.allocatedLeafHeads d (fixedGatePlan d x) x z C,
        currentSelectedHeadCost d x z C owner rootStar R eligible T a.head i)-
      (704/5 : ℝ)*(∑ i ∈ U \ (a.paidLeafGuardHeads d (fixedGatePlan d x) x ∪ NJ.filter (fun i => i ∈ U)), m i) := by
  have hP := fixedGatePlan_tree d x
  have hscore : ScoreComparisons d x (fixedCriticalHeads d x z eligible) :=
    (scoredDFS_comparisons G x hs hconnected root eligible heligible).restrict d (Finset.filter_subset _ _)
  have hq : ∀ s : (d).tree.Child, 0 ≤ x ((d).treeEdge s) := fun s => hx.1 _
  have hpack : ∀ s, edgeSum z ((d).backGroup s) ≤ 2-x ((d).treeEdge s) :=
    fixed_projection_star_pack d hs hx hcap hn (allFullOverrideTargets d x) hprojection
  have hsmall := scoredDFS_small_projected_back G x z hs hconnected root hzx
  have hbcap : ∀ s, (projectedOutgoingCoupon d x z) s ≤ 1 := fun s =>
    projectedOutgoingCoupon_cap d x z s (by have h := hpack s; have hn := hq s; linarith)
  have hbout := fixedGatePlan_coupon_outside d x z hx.1 hzx
  have hledger := weighted_gain_canonical_no_unpaid_leaf_budget G x z hs hconnected root hc
    x₀ hx₀ hpositive (fixedGatePlan d x) hP t ht f hf hb a ha hcan hx hcap hz hzx (fixedCriticalHeads d x z eligible) hscore T hTS hT
    (projectedOutgoingCoupon d x z) hbcap hbout (fun s => x ((d).treeEdge s)) hq hpack hsmall hn hprojection C owner ho rootStar hrootStar R Q hQ
    hrep hbacks m hm0 hm hmprojected hguarded hconn hloss hmpositive hconnectors hterminal
  have hcost := a.remaining_head_cost_identity d (fixedGatePlan d x) hP t ht f hf hb ha hcan x z C
    owner rootStar R eligible T (a.allocatedLeafHeads d (fixedGatePlan d x) x z C)
    (fun i hi => a.allocatedLeafHeads_unselected d hs hc x z hx hn hcap hprojection C (fixedGatePlan d x) hP t ht f hf hb ha hcan i hi)
  dsimp only at hledger ⊢
  simp only [canonicalHeadLoad,GatedDrops.allocatedLeafHeads] at hcost ⊢
  linarith only [hledger,hcost]

end TSP.Improvements20261105

end

-- GainCanonicalExtendedUnmatchedBoundaryBudget
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000


/-! The actual fixed gates, critical rule, packing and coupons are
substituted in the leaf ledger. The remaining sum is exactly the local
selected-head cost used by the subsequent role estimates. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hconnected : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hconnected root

theorem weighted_gain_canonical_extended_unmatched_boundary_budget (eligible : Finset (d).tree.Child) (hc : IsTwoVertexConnected G)
    (x₀ : E → ℝ) (hx₀ : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpositive : ∀ e, 0 < x₀ e)
    (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d (fixedGatePlan d x)) f)
    (hb : RealFlowBounds (gatedLower d (fixedGatePlan d x)) (gatedAugmentedUpper d (fixedGatePlan d x) t) f)
    (a : GatedDrops d) (ha : a.Admissible d (fixedGatePlan d x)) (hcan : CanonicalGatedFor d (fixedGatePlan d x) t f (a.potential d (fixedGatePlan d x)))
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hz : ∀ e, 0 ≤ z e) (hzx : ∀ e, z e ≤ x e)
    (heligible : ∀ s ∈ eligible, ScoredStar d x s)
    (heligibleAll : ∀ s, ScoredStar d x s → s ∈ eligible)
    (T : Finset (d).tree.Child) (hTS : T ⊆ (fixedCriticalHeads d x z eligible))
    (hT : ∀ s ∈ T, 2 ≤ (a.componentHeads d (fixedGatePlan d x) (a.headComponent d (fixedGatePlan d x) s)).card)
    (hn : 2 ≤ Fintype.card V)
    (hprojection : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hrootStar : (d).centers rootStar = (d).tree.root)
    (R : E ⊕ (d).StarIndex → ℝ)
    (Q : E ⊕ (d).StarIndex → ℝ) (hQ : Q ∈ projectedFrameworkTwo G (d).centers owner)
    (hrep : ∀ c, Q (.inl ((d).treeEdge c)) = x ((d).treeEdge c)/2+fixedQIncrease d x (fixedPositiveTerminalChildren d x) c)
    (hbacks : ∀ e ∈ (d).backEdges, Q (.inl e) = 1-x e/2)
    (m : (d).StarIndex → ℝ) (hm0 : ∀ i ∈ fixedZeroTerminalHeads d x, 0 ≤ m i)
    (hm : ∀ i ∈ fixedZeroTerminalHeads d x, (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
      max (x ((d).treeEdge i.1)-zeroGuardCapacity d x Q i) 0) 0 ≤ m i)
    (hmprojected : ∀ i ∈ projectedZeroTerminalHeads d z,
      (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
        max (x ((d).treeEdge i.1)-projectedZeroGuardCapacity d x z Q i) 0) 0 ≤ m i)
    (hguarded : ∀ i : (d).StarIndex, edgeSum z ((d).backGroup i.1) ≤ 1 →
      max (R (.inr i)-edgeSum x ((d).stars i)/2)
        (((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2) ≤
          -zeroQCredit d x Q i)
    (hconn : FixedQConnectorValues d x hx hn hcap R)
    (hloss : ∀ i, edgeSum Q (starRepresentatives (d).stars i)-edgeSum R (starRepresentatives (d).stars i) ≤
      (15/44 : ℝ)*(if i ∈ projectedZeroTerminalHeads d z then projectedZeroGuardCapacity d x z Q i else 0)+
      2*(if i ∈ fixedPositiveTerminalHeads d x then (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1 else 0))
    (hmpositive : ∀ i ∈ fixedPositiveTerminalHeads d x,
      m i = (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1)
    (hconnectors : ∀ i : (d).StarIndex, R (.inr i) = Q (.inr i))
    (hterminal : ∀ i ∈ fixedPositiveTerminalHeads d x,
      ((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2 ≤
        -x ((d).treeEdge i.1)-preliminaryQIncrease d x i.1) :
    let L := a.paidLeafRoots d (fixedGatePlan d x) x
    let J := a.paidLeafHeads d (fixedGatePlan d x) x
    let KJ := pairStarHeads d (a.KLeafPairs d (fixedGatePlan d x) x z C)
    let ML := a.multiplePairLeafRoots d (fixedGatePlan d x) x z C
    let MJ := pairStarHeads d (a.matchingPairsForRoots d (fixedGatePlan d x) x z C ML)
    let LL := a.largeRemainingLeafRoots d (fixedGatePlan d x) x z C
    let LJ := a.componentStarUnion d (fixedGatePlan d x) LL
    let SL := a.solePairLeafRoots d (fixedGatePlan d x) x z C
    let SJ := a.componentStarUnion d (fixedGatePlan d x) SL
    let EL := a.oneExtraBackLeafRoots d (fixedGatePlan d x) x z C
    let EJ := a.componentStarUnion d (fixedGatePlan d x) EL
    let BL := a.twoBackSingleLeafRoots d (fixedGatePlan d x) x z C
    let BJ := a.componentStarUnion d (fixedGatePlan d x) BL
    let DL := a.twoBackTwoHeadLeafRoots d (fixedGatePlan d x) x z C
    let DJ := a.componentStarUnion d (fixedGatePlan d x) DL
    let NL := a.noPairLeafRoots d (fixedGatePlan d x) x z C
    let NJ := a.componentStarUnion d (fixedGatePlan d x) NL
    let U := projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x
    let J0 := a.componentStarUnion d (fixedGatePlan d x) (a.zeroLeafRoots d (fixedGatePlan d x) x)
    let H := a.internalUnmatchedHeads d (fixedGatePlan d x) x z C
    let M := a.internalMatchingTargets d (fixedGatePlan d x) x z C
    let HQ := a.selectedHighQHeads d x z C
    let cost := guardedNormalizedHeadCost d x z C owner rootStar R a
    48*a.value d (fixedGatePlan d x) (fun _ => 0)+(∑ i : (d).StarIndex, cost i)-
      (704/5 : ℝ)*(∑ i ∈ U, m i) ≤
      (-24*((a.selectedRootHeads d).card : ℝ))-
      (162/19)*(∑ r ∈ a.internalComponents d (fixedGatePlan d x), (a.incidenceEdgeCount d (fixedGatePlan d x) z (fixedCriticalHeads d x z eligible) r : ℝ))+
      (216+20720/519)*(edgeSum x Finset.univ-Fintype.card V) - cutSaving d x z a (fixedCriticalHeads d x z eligible) T - weightedLeafFee d x z C (fixedGatePlan d x) a-12*Chapter11.totalOverage d x+
      (4*∑ i ∈ KJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ MJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ LJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ SJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ EJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ BJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ DJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ NJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ HQ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ H, (((d).backGroup i.1).card : ℝ))+
      (24*∑ p ∈ extendedResidualOutside d x z a.head H M, actualCouponResidual d x z p.1)-
      (24*∑ i ∈ M, retainedSelectedResidual d x z a.head i)+
      (∑ i ∈ ((Finset.univ \ a.allocatedLeafHeads d (fixedGatePlan d x) x z C) \ HQ) \ H,
        currentSelectedHeadCost d x z C owner rootStar R eligible T a.head i)-
      (704/5 : ℝ)*(∑ i ∈ U \ (a.paidLeafGuardHeads d (fixedGatePlan d x) x ∪ NJ.filter (fun i => i ∈ U)), m i) := by
  have hconnQ : FixedQConnectorValues d x hx hn hcap Q := by
    constructor
    · intro i
      rw [← hconnectors]
      exact hconn.1 i
    · intro i hi
      rw [← hconnectors]
      exact hconn.2 i hi
  have hledger := weighted_gain_canonical_actual_selected_leaf_budget G x z hs hconnected root eligible hc
    x₀ hx₀ hpositive t ht f hf hb a ha hcan hx hcap hz hzx heligible T hTS hT
    hn hprojection C owner ho rootStar hrootStar R Q hQ hrep hbacks m hm0 hm hmprojected
    hguarded hconn hloss hmpositive hconnectors hterminal
  have hhq := canonical_selected_high_q_family_payment G x z hs hconnected root hx hn hcap hprojection hz hzx C
    owner ho rootStar hrootStar Q R hconnQ hconn hrep hbacks hloss hterminal hguarded eligible T a ha
  let UH := a.internalUnmatchedHeads d (fixedGatePlan d x) x z C
  let MT := a.internalMatchingTargets d (fixedGatePlan d x) x z C
  have hUH (i : (d).StarIndex) (hi : i ∈ UH) :
      i.1 ∉ matchingEndpoints id (unaryNext d) C.matching ∧ (d).centers i ≠ (d).tree.root ∧
        i ∉ a.selectedHighQHeads d x z C := by
    have hh := Finset.mem_filter.mp hi
    exact ⟨hh.2.2,hh.2.1,fun hj => (Finset.mem_sdiff.mp hh.1).2 (Finset.mem_union_right _ hj)⟩
  have hpay := scoredDFS_extended_unmatched_settlement G x z hs hconnected root hx hn hcap hz hzx hprojection C owner ho rootStar hrootStar Q R hconnQ hconn hrep hbacks hloss hterminal hguarded eligible T a ha UH hUH heligibleAll MT
    (a.internalUnmatched_disjoint_matchingTargets d (fixedGatePlan d x) x z C)
    (a.internalMatchingTargets_not_source d (fixedGatePlan d x) x z C)
  have hdis := a.selectedHighQHeads_disjoint_allocated d hs hc x z hx hn hcap hprojection C
    (fixedGatePlan d x) (fixedGatePlan_tree d x) t ht f hf hb ha hcan
  have hHQ : a.selectedHighQHeads d x z C ⊆ Finset.univ \ a.allocatedLeafHeads d (fixedGatePlan d x) x z C := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hj => Finset.disjoint_left.mp hdis hi hj⟩
  have hH : a.internalUnmatchedHeads d (fixedGatePlan d x) x z C ⊆
      (Finset.univ \ a.allocatedLeafHeads d (fixedGatePlan d x) x z C) \ a.selectedHighQHeads d x z C := by
    intro i hi
    have hh := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hj => hh (Finset.mem_union_left _ hj)⟩,
      fun hj => hh (Finset.mem_union_right _ hj)⟩
  have hpartHQ := Finset.sum_sdiff hHQ (f := currentSelectedHeadCost d x z C owner rootStar R eligible T a.head)
  have hpartH := Finset.sum_sdiff hH (f := currentSelectedHeadCost d x z C owner rootStar R eligible T a.head)
  dsimp only at hledger hpay ⊢
  linarith only [hledger,hhq,hpay,hpartHQ,hpartH]

end TSP.Improvements20261105

end

-- GainCanonicalExtendedRemainingMatchingBudget
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

/-! The actual fixed gates, critical rule, packing and coupons are
substituted in the leaf ledger. The remaining sum is exactly the local
selected-head cost used by the subsequent role estimates. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hconnected : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hconnected root

theorem weighted_gain_canonical_extended_remaining_matching_budget (eligible : Finset (d).tree.Child) (hc : IsTwoVertexConnected G)
    (x₀ : E → ℝ) (hx₀ : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpositive : ∀ e, 0 < x₀ e)
    (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d (fixedGatePlan d x)) f)
    (hb : RealFlowBounds (gatedLower d (fixedGatePlan d x)) (gatedAugmentedUpper d (fixedGatePlan d x) t) f)
    (a : GatedDrops d) (ha : a.Admissible d (fixedGatePlan d x)) (hcan : CanonicalGatedFor d (fixedGatePlan d x) t f (a.potential d (fixedGatePlan d x)))
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hz : ∀ e, 0 ≤ z e) (hzx : ∀ e, z e ≤ x e)
    (heligible : ∀ s ∈ eligible, ScoredStar d x s)
    (heligibleAll : ∀ s, ScoredStar d x s → s ∈ eligible)
    (T : Finset (d).tree.Child) (hTS : T ⊆ (fixedCriticalHeads d x z eligible))
    (hT : ∀ s ∈ T, 2 ≤ (a.componentHeads d (fixedGatePlan d x) (a.headComponent d (fixedGatePlan d x) s)).card)
    (hn : 2 ≤ Fintype.card V)
    (hprojection : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hrootStar : (d).centers rootStar = (d).tree.root)
    (R : E ⊕ (d).StarIndex → ℝ)
    (Q : E ⊕ (d).StarIndex → ℝ) (hQ : Q ∈ projectedFrameworkTwo G (d).centers owner)
    (hrep : ∀ c, Q (.inl ((d).treeEdge c)) = x ((d).treeEdge c)/2+fixedQIncrease d x (fixedPositiveTerminalChildren d x) c)
    (hbacks : ∀ e ∈ (d).backEdges, Q (.inl e) = 1-x e/2)
    (m : (d).StarIndex → ℝ) (hm0 : ∀ i ∈ fixedZeroTerminalHeads d x, 0 ≤ m i)
    (hm : ∀ i ∈ fixedZeroTerminalHeads d x, (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
      max (x ((d).treeEdge i.1)-zeroGuardCapacity d x Q i) 0) 0 ≤ m i)
    (hmprojected : ∀ i ∈ projectedZeroTerminalHeads d z,
      (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
        max (x ((d).treeEdge i.1)-projectedZeroGuardCapacity d x z Q i) 0) 0 ≤ m i)
    (hguarded : ∀ i : (d).StarIndex, edgeSum z ((d).backGroup i.1) ≤ 1 →
      max (R (.inr i)-edgeSum x ((d).stars i)/2)
        (((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2) ≤
          -zeroQCredit d x Q i)
    (hconn : FixedQConnectorValues d x hx hn hcap R)
    (hloss : ∀ i, edgeSum Q (starRepresentatives (d).stars i)-edgeSum R (starRepresentatives (d).stars i) ≤
      (15/44 : ℝ)*(if i ∈ projectedZeroTerminalHeads d z then projectedZeroGuardCapacity d x z Q i else 0)+
      2*(if i ∈ fixedPositiveTerminalHeads d x then (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1 else 0))
    (hmpositive : ∀ i ∈ fixedPositiveTerminalHeads d x,
      m i = (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1)
    (hconnectors : ∀ i : (d).StarIndex, R (.inr i) = Q (.inr i))
    (hterminal : ∀ i ∈ fixedPositiveTerminalHeads d x,
      ((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2 ≤
        -x ((d).treeEdge i.1)-preliminaryQIncrease d x i.1) :
    let L := a.paidLeafRoots d (fixedGatePlan d x) x
    let J := a.paidLeafHeads d (fixedGatePlan d x) x
    let KJ := pairStarHeads d (a.KLeafPairs d (fixedGatePlan d x) x z C)
    let ML := a.multiplePairLeafRoots d (fixedGatePlan d x) x z C
    let MJ := pairStarHeads d (a.matchingPairsForRoots d (fixedGatePlan d x) x z C ML)
    let LL := a.largeRemainingLeafRoots d (fixedGatePlan d x) x z C
    let LJ := a.componentStarUnion d (fixedGatePlan d x) LL
    let SL := a.solePairLeafRoots d (fixedGatePlan d x) x z C
    let SJ := a.componentStarUnion d (fixedGatePlan d x) SL
    let EL := a.oneExtraBackLeafRoots d (fixedGatePlan d x) x z C
    let EJ := a.componentStarUnion d (fixedGatePlan d x) EL
    let BL := a.twoBackSingleLeafRoots d (fixedGatePlan d x) x z C
    let BJ := a.componentStarUnion d (fixedGatePlan d x) BL
    let DL := a.twoBackTwoHeadLeafRoots d (fixedGatePlan d x) x z C
    let DJ := a.componentStarUnion d (fixedGatePlan d x) DL
    let NL := a.noPairLeafRoots d (fixedGatePlan d x) x z C
    let NJ := a.componentStarUnion d (fixedGatePlan d x) NL
    let U := projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x
    let J0 := a.componentStarUnion d (fixedGatePlan d x) (a.zeroLeafRoots d (fixedGatePlan d x) x)
    let H := a.internalUnmatchedHeads d (fixedGatePlan d x) x z C
    let M := a.internalMatchingTargets d (fixedGatePlan d x) x z C
    let HQ := a.selectedHighQHeads d x z C
    let cost := guardedNormalizedHeadCost d x z C owner rootStar R a
    48*a.value d (fixedGatePlan d x) (fun _ => 0)+(∑ i : (d).StarIndex, cost i)-
      (704/5 : ℝ)*(∑ i ∈ U, m i) ≤
      (-24*((a.selectedRootHeads d).card : ℝ))-
      (162/19)*(∑ r ∈ a.internalComponents d (fixedGatePlan d x), (a.incidenceEdgeCount d (fixedGatePlan d x) z (fixedCriticalHeads d x z eligible) r : ℝ))+
      (216+20720/519)*(edgeSum x Finset.univ-Fintype.card V) - cutSaving d x z a (fixedCriticalHeads d x z eligible) T - weightedLeafFee d x z C (fixedGatePlan d x) a-12*Chapter11.totalOverage d x+
      (4*∑ i ∈ KJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ MJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ LJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ SJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ EJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ BJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ DJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ NJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ HQ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ H, (((d).backGroup i.1).card : ℝ))+
      (∑ p ∈ a.internalMatchingPairs d (fixedGatePlan d x) x z C,
        (currentSelectedHeadCost d x z C owner rootStar R eligible T a.head p.1+
          currentSelectedHeadCost d x z C owner rootStar R eligible T a.head p.2-
          24*retainedSelectedResidual d x z a.head p.2+
          24*extendedResidualIncomingDebt d x z a.head H M p.1))+
      (∑ i ∈ a.remainingRootHeads d (fixedGatePlan d x) x z C,
        currentSelectedHeadCost d x z C owner rootStar R eligible T a.head i)-
      (704/5 : ℝ)*(∑ i ∈ U \ (a.paidLeafGuardHeads d (fixedGatePlan d x) x ∪ NJ.filter (fun i => i ∈ U)), m i) := by
  have hledger := weighted_gain_canonical_extended_unmatched_boundary_budget G x z hs hconnected root eligible hc
    x₀ hx₀ hpositive t ht f hf hb a ha hcan hx hcap hz hzx heligible heligibleAll T hTS hT
    hn hprojection C owner ho rootStar hrootStar R Q hQ hrep hbacks m hm0 hm hmprojected
    hguarded hconn hloss hmpositive hconnectors hterminal
  have hid := extended_internal_matching_ledger_identity d hs hc x z hx hn hcap hprojection C
    (fixedGatePlan d x) (fixedGatePlan_tree d x) t ht f hf hb a ha hcan
    (currentSelectedHeadCost d x z C owner rootStar R eligible T a.head)
  simp only [GatedDrops.afterUnmatchedHeads] at hid
  dsimp only at hledger ⊢
  linarith only [hledger,hid]

end TSP.Improvements20261105

end

-- GainCanonicalExtendedRemainingRootMatchingBudget
section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

/-! The actual fixed gates, critical rule, packing and coupons are
substituted in the leaf ledger. The remaining sum is exactly the local
selected-head cost used by the subsequent role estimates. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hconnected : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hconnected root

theorem weighted_gain_canonical_extended_remaining_root_matching_budget (eligible : Finset (d).tree.Child) (hc : IsTwoVertexConnected G)
    (x₀ : E → ℝ) (hx₀ : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpositive : ∀ e, 0 < x₀ e)
    (t : (d).tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d (fixedGatePlan d x)) f)
    (hb : RealFlowBounds (gatedLower d (fixedGatePlan d x)) (gatedAugmentedUpper d (fixedGatePlan d x) t) f)
    (a : GatedDrops d) (ha : a.Admissible d (fixedGatePlan d x)) (hcan : CanonicalGatedFor d (fixedGatePlan d x) t f (a.potential d (fixedGatePlan d x)))
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hz : ∀ e, 0 ≤ z e) (hzx : ∀ e, z e ≤ x e)
    (heligible : ∀ s ∈ eligible, ScoredStar d x s)
    (heligibleAll : ∀ s, ScoredStar d x s → s ∈ eligible)
    (T : Finset (d).tree.Child) (hTS : T ⊆ (fixedCriticalHeads d x z eligible))
    (hT : ∀ s ∈ T, 2 ≤ (a.componentHeads d (fixedGatePlan d x) (a.headComponent d (fixedGatePlan d x) s)).card)
    (hn : 2 ≤ Fintype.card V)
    (hprojection : ∀ s, edgeSum z ((d).backGroup s) = edgeSum x ((d).backGroup s)-
      fixedRemoval d x (allFullOverrideTargets d x) s)
    (C : ProjectedCoverWitness d x z (415/2) (704/5))
    (owner : E → Option (d).StarIndex) (ho : ValidOwner (d).stars owner)
    (rootStar : (d).StarIndex) (hrootStar : (d).centers rootStar = (d).tree.root)
    (R : E ⊕ (d).StarIndex → ℝ)
    (Q : E ⊕ (d).StarIndex → ℝ) (hQ : Q ∈ projectedFrameworkTwo G (d).centers owner)
    (hrep : ∀ c, Q (.inl ((d).treeEdge c)) = x ((d).treeEdge c)/2+fixedQIncrease d x (fixedPositiveTerminalChildren d x) c)
    (hbacks : ∀ e ∈ (d).backEdges, Q (.inl e) = 1-x e/2)
    (m : (d).StarIndex → ℝ) (hm0 : ∀ i ∈ fixedZeroTerminalHeads d x, 0 ≤ m i)
    (hm : ∀ i ∈ fixedZeroTerminalHeads d x, (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
      max (x ((d).treeEdge i.1)-zeroGuardCapacity d x Q i) 0) 0 ≤ m i)
    (hmprojected : ∀ i ∈ projectedZeroTerminalHeads d z,
      (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
        max (x ((d).treeEdge i.1)-projectedZeroGuardCapacity d x z Q i) 0) 0 ≤ m i)
    (hguarded : ∀ i : (d).StarIndex, edgeSum z ((d).backGroup i.1) ≤ 1 →
      max (R (.inr i)-edgeSum x ((d).stars i)/2)
        (((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2) ≤
          -zeroQCredit d x Q i)
    (hconn : FixedQConnectorValues d x hx hn hcap R)
    (hloss : ∀ i, edgeSum Q (starRepresentatives (d).stars i)-edgeSum R (starRepresentatives (d).stars i) ≤
      (15/44 : ℝ)*(if i ∈ projectedZeroTerminalHeads d z then projectedZeroGuardCapacity d x z Q i else 0)+
      2*(if i ∈ fixedPositiveTerminalHeads d x then (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1 else 0))
    (hmpositive : ∀ i ∈ fixedPositiveTerminalHeads d x,
      m i = (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1)
    (hconnectors : ∀ i : (d).StarIndex, R (.inr i) = Q (.inr i))
    (hterminal : ∀ i ∈ fixedPositiveTerminalHeads d x,
      ((d).stars i).card-1-edgeSum R (starRepresentatives (d).stars i)-edgeSum x ((d).stars i)/2 ≤
        -x ((d).treeEdge i.1)-preliminaryQIncrease d x i.1) :
    let L := a.paidLeafRoots d (fixedGatePlan d x) x
    let J := a.paidLeafHeads d (fixedGatePlan d x) x
    let KJ := pairStarHeads d (a.KLeafPairs d (fixedGatePlan d x) x z C)
    let ML := a.multiplePairLeafRoots d (fixedGatePlan d x) x z C
    let MJ := pairStarHeads d (a.matchingPairsForRoots d (fixedGatePlan d x) x z C ML)
    let LL := a.largeRemainingLeafRoots d (fixedGatePlan d x) x z C
    let LJ := a.componentStarUnion d (fixedGatePlan d x) LL
    let SL := a.solePairLeafRoots d (fixedGatePlan d x) x z C
    let SJ := a.componentStarUnion d (fixedGatePlan d x) SL
    let EL := a.oneExtraBackLeafRoots d (fixedGatePlan d x) x z C
    let EJ := a.componentStarUnion d (fixedGatePlan d x) EL
    let BL := a.twoBackSingleLeafRoots d (fixedGatePlan d x) x z C
    let BJ := a.componentStarUnion d (fixedGatePlan d x) BL
    let DL := a.twoBackTwoHeadLeafRoots d (fixedGatePlan d x) x z C
    let DJ := a.componentStarUnion d (fixedGatePlan d x) DL
    let NL := a.noPairLeafRoots d (fixedGatePlan d x) x z C
    let NJ := a.componentStarUnion d (fixedGatePlan d x) NL
    let U := projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x
    let J0 := a.componentStarUnion d (fixedGatePlan d x) (a.zeroLeafRoots d (fixedGatePlan d x) x)
    let H := a.internalUnmatchedHeads d (fixedGatePlan d x) x z C
    let M := a.internalMatchingTargets d (fixedGatePlan d x) x z C
    let HQ := a.selectedHighQHeads d x z C
    let cost := guardedNormalizedHeadCost d x z C owner rootStar R a
    48*a.value d (fixedGatePlan d x) (fun _ => 0)+(∑ i : (d).StarIndex, cost i)-
      (704/5 : ℝ)*(∑ i ∈ U, m i) ≤
      ((415/2 : ℝ)-4)-
      (162/19)*(∑ r ∈ a.internalComponents d (fixedGatePlan d x), (a.incidenceEdgeCount d (fixedGatePlan d x) z (fixedCriticalHeads d x z eligible) r : ℝ))+
      (216+20720/519)*(edgeSum x Finset.univ-Fintype.card V) - cutSaving d x z a (fixedCriticalHeads d x z eligible) T - weightedLeafFee d x z C (fixedGatePlan d x) a-12*Chapter11.totalOverage d x+
      (4*∑ i ∈ KJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ MJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ LJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ SJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ EJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ BJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ DJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ NJ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ HQ, (((d).backGroup i.1).card : ℝ))+
      (4*∑ i ∈ H, (((d).backGroup i.1).card : ℝ))+
      (∑ p ∈ a.internalMatchingPairs d (fixedGatePlan d x) x z C,
        (currentSelectedHeadCost d x z C owner rootStar R eligible T a.head p.1+
          currentSelectedHeadCost d x z C owner rootStar R eligible T a.head p.2-
          24*retainedSelectedResidual d x z a.head p.2+
          24*extendedResidualIncomingDebt d x z a.head H M p.1))+
      (4*∑ i ∈ a.remainingRootHeads d (fixedGatePlan d x) x z C,
        (((d).backGroup i.1).card : ℝ))-
      (704/5 : ℝ)*(∑ i ∈ U \ (a.paidLeafGuardHeads d (fixedGatePlan d x) x ∪ NJ.filter (fun i => i ∈ U)), m i) := by
  have hconnQ : FixedQConnectorValues d x hx hn hcap Q := by
    constructor
    · intro i
      rw [← hconnectors]
      exact hconn.1 i
    · intro i hi
      rw [← hconnectors]
      exact hconn.2 i hi
  have hledger := weighted_gain_canonical_extended_remaining_matching_budget G x z hs hconnected root eligible hc
    x₀ hx₀ hpositive t ht f hf hb a ha hcan hx hcap hz hzx heligible heligibleAll T hTS hT
    hn hprojection C owner ho rootStar hrootStar R Q hQ hrep hbacks m hm0 hm hmprojected
    hguarded hconn hloss hmpositive hconnectors hterminal
  have hroots := scoredDFS_remaining_root_family_payment G x z hs hconnected root hc hx hn hcap
    hz hzx hprojection C owner ho rootStar hrootStar Q R hconnQ hconn hrep hbacks hloss
    hterminal hguarded eligible T (fixedGatePlan d x) a ha
  dsimp only at hledger ⊢
  linarith only [hledger,hroots]

end TSP.Improvements20261105

end

section
namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
set_option maxHeartbeats 5000000
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable {G : Graph V E} (d : DFSData G) {x z : E → ℝ}

noncomputable def weightedFee (x : E → ℝ) (p : Cell d) : ℝ := (41/519+1/6670)*weight d x p.1.1

theorem weighted_fee_nonneg (x : E → ℝ) (p : Cell d) : 0 ≤ weightedFee d x p :=
  mul_nonneg (by norm_num) (le_max_right _ _)

theorem weighted_fee_total (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V)
    (hb : ∀ e, x e ≤ 1) {x₀ : E → ℝ} (Z : Projection d x₀ x z) (C : Cover d x z) :
    (41/519+1/6670)*totalH d C = ∑ p ∈ fixedMatchingStarPairs d x z C, weightedFee d x p := by
  let b : Cell d → d.tree.Child := fun p => p.1.1
  have hi : Set.InjOn b (fixedMatchingStarPairs d x z C) := fun p hp q hq he =>
    fixedMatchingStarPairs_fst_injective d x z C hp hq (Subtype.ext he)
  have he : (fixedMatchingStarPairs d x z C).image b = C.matching := by
    ext v
    exact mem_image.trans ⟨fun ⟨p,hp,e⟩ => e ▸ (mem_filter.mp hp).2.1,
      fixedMatchingStarPair_exists d hs x z hx hn hb Z.mass C v⟩
  unfold totalH weightedFee
  rw [← he, sum_image hi, mul_sum]

theorem weighted_fee_paid (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    (hn : 2 ≤ Fintype.card V) (hw : Winner d x) (C : Cover d x z) (I : Finset d.StarIndex) :
    (∑ p ∈ (fixedMatchingStarPairs d x z C).filter (fun p => p.1 ∈ I), weightedFee d x p) ≤
       4*∑ i ∈ I, backs d i.1 := by
  let J := (fixedMatchingStarPairs d x z C).filter (fun p => p.1 ∈ I)
  have hi : Set.InjOn Prod.fst J := fun p hp q hq he =>
    fixedMatchingStarPairs_fst_injective d x z C (mem_filter.mp hp).1 (mem_filter.mp hq).1 he
  have hsub : J.image Prod.fst ⊆ I := by
    intro i hii
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hii
    exact (mem_filter.mp hp).2
  have hu := sum_le_sum_of_subset_of_nonneg hsub (f:=fun i => backs d i.1)
    (fun i _ _ => Nat.cast_nonneg _)
  rw [sum_image hi] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hl := C.link_subset (mem_filter.mp (mem_filter.mp hp).1).2.1
  have ht : 2 ≤ backs d p.1.1 := by
    unfold backs
    exact_mod_cast surviving_positive_two_backs d x hx hn hb _ (mem_filter.mp hl).2.2.1
  unfold weightedFee
  linarith only [link_price d hs hx hb hw _ hl,ht]
end TSP.Charged

end
section
namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
set_option maxHeartbeats 5000000
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable {G : Graph V E} (d : DFSData G) {x z : E → ℝ}

theorem weighted_fee_union (x : E → ℝ) (A B : Finset (Cell d)) :
    (∑ p ∈ A ∪ B, weightedFee d x p) ≤ (∑ p ∈ A, weightedFee d x p)+(∑ p ∈ B, weightedFee d x p) := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => weighted_fee_nonneg d x p)

theorem weighted_fee_cover (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V)
    (hb : ∀ e, x e ≤ 1) (hw : Winner d x) {x₀ : E → ℝ} (Z : Projection d x₀ x z)
    (C : Cover d x z) (P : GatePlan d) (a : GatedDrops d) :
    (41/519+1/6670)*totalH d C ≤
      4*(∑ i ∈ a.paidLeafHeads d P x, backs d i.1) + weightedLeafFee d x z C P a +
        (∑ p ∈ a.internalMatchingPairs d P x z C, weightedFee d x p) := by
  let T := fixedMatchingStarPairs d x z C
  let I := a.paidLeafHeads d P x
  let A := T.filter (fun p => p.1 ∈ I)
  let J := a.internalMatchingPairs d P x z C
  let M := a.matchingPairsForRoots d P x z C (a.multiplePairLeafRoots d P x z C)
  let L := a.matchingPairsForRoots d P x z C (a.largeRemainingLeafRoots d P x z C)
  let S := a.matchingPairsForRoots d P x z C (a.solePairLeafRoots d P x z C)
  let E1 := a.matchingPairsForRoots d P x z C (a.oneExtraBackLeafRoots d P x z C)
  let B := a.matchingPairsForRoots d P x z C (a.twoBackSingleLeafRoots d P x z C)
  let D := a.matchingPairsForRoots d P x z C (a.twoBackTwoHeadLeafRoots d P x z C)

  let U := A ∪ M ∪ L ∪ S ∪ E1 ∪ B ∪ D ∪ J
  have hsub : T.filter (fun p => 0 < weight d x p.1.1) ⊆ U := by
    intro p hp
    obtain ⟨ht,hw'⟩ := mem_filter.mp hp
    have hi := (mem_filter.mp ht).2.1
    have hq := outside_high d hs hx C a p.1 hi hw'
    have lift (F : Finset (FlowVertex d)) (h : p.1 ∈ a.componentStarUnion d P F) :
        p ∈ a.matchingPairsForRoots d P x z C F := by
      obtain ⟨r,hr,hi⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨ht,(mem_filter.mp hi).2⟩⟩
    simp only [U, mem_union]
    by_cases hall : p.1 ∈ a.allocatedLeafHeads d P x z C
    · simp only [GatedDrops.allocatedLeafHeads,mem_union] at hall
      rcases hall with (((((((h|h)|h)|h)|h)|h)|h)|h)|h
      · have hh : p ∈ A := mem_filter.mpr ⟨ht,h⟩
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hh)))))))
      · exact (no_K d C P a p.1 hi h).elim
      · have hh : p ∈ M := by
          rcases mem_union.mp h with h|h
          · obtain ⟨q,hq',he⟩ := mem_image.mp h
            have heq := fixedMatchingStarPairs_fst_injective d x z C
              (a.matchingPairsForRoots_subset d P x z C _ hq') ht he
            exact heq ▸ hq'
          · obtain ⟨q,hq',he⟩ := mem_image.mp h
            exact (disjoint_left.mp (fixedMatchingStarPairs_endpoints_disjoint d x z C)
              (mem_image.mpr ⟨p,ht,rfl⟩)
              (mem_image.mpr ⟨q,a.matchingPairsForRoots_subset d P x z C _ hq',he⟩)).elim
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))))
      · have hh : p ∈ L := lift _ h
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))
      · have hh : p ∈ S := lift _ h
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))
      · have hh : p ∈ E1 := lift _ h
        exact (Or.inl (Or.inl (Or.inl (Or.inr hh))))
      · have hh : p ∈ B := lift _ h
        exact (Or.inl (Or.inl (Or.inr hh)))
      · have hh : p ∈ D := lift _ h
        exact (Or.inl (Or.inr hh))

      · obtain ⟨r,hr,hh⟩ := mem_biUnion.mp (lift _ h)
        rw [(mem_filter.mp hr).2.2.2] at hh
        exact (notMem_empty _ hh).elim
    · exact Or.inr (mem_filter.mpr ⟨ht,hall,hq⟩)
  have he : (∑ p ∈ T.filter (fun p => 0 < weight d x p.1.1), weightedFee d x p) =
      (41/519+1/6670)*totalH d C := by
    rw [weighted_fee_total d hs hx hn hb Z C]
    apply sum_subset (filter_subset _ _)
    intro p hp h
    have hh : weight d x p.1.1 ≤ 0 := le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hp,h'⟩))
    unfold weightedFee
    rw [le_antisymm hh (le_max_right _ _), mul_zero]
  have hu := sum_le_sum_of_subset_of_nonneg hsub (f:=weightedFee d x) (fun p _ _ => weighted_fee_nonneg d x p)
  rw [he] at hu
  have hf (F : Finset (FlowVertex d)) :
      (∑ p ∈ a.matchingPairsForRoots d P x z C F, weightedFee d x p) =
        ∑ r ∈ F, ∑ p ∈ a.matchingPairsAt d P x z C r, weightedFee d x p :=
    sum_biUnion (fun r (_ : r ∈ F) s (_ : s ∈ F) h => a.matchingPairsAt_disjoint d P x z C r s h)
  have ha := weighted_fee_paid d hs hx hb hn hw C I
  change (∑ p ∈ A, weightedFee d x p) ≤ _ at ha
  unfold weightedLeafFee
  have hu0 := weighted_fee_union d x (A) M
  have hu1 := weighted_fee_union d x (A ∪ M) L
  have hu2 := weighted_fee_union d x (A ∪ M ∪ L) S
  have hu3 := weighted_fee_union d x (A ∪ M ∪ L ∪ S) E1
  have hu4 := weighted_fee_union d x (A ∪ M ∪ L ∪ S ∪ E1) B
  have hu5 := weighted_fee_union d x (A ∪ M ∪ L ∪ S ∪ E1 ∪ B) D
  have hu6 := weighted_fee_union d x (A ∪ M ∪ L ∪ S ∪ E1 ∪ B ∪ D) J
  have hf0 := hf (a.largeRemainingLeafRoots d P x z C)
  have hf1 := hf (a.solePairLeafRoots d P x z C)
  have hf2 := hf (a.oneExtraBackLeafRoots d P x z C)
  have hf3 := hf (a.twoBackSingleLeafRoots d P x z C)
  have hf4 := hf (a.twoBackTwoHeadLeafRoots d P x z C)
  unfold weightedFee at *
  linarith only [ha,hu,hu0,hu1,hu2,hu3,hu4,hu5,hu6,hf0,hf1,hf2,hf3,hf4]
end TSP.Charged

end
