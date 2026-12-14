import RefineLedger
namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

noncomputable def weightedAllowance (x₀ : E → ℝ) (C : Cover d x z) : ℝ :=
  priceP-4+(216+20720/519)*excess G-12*allOverage d x +
    4*(d.backEdges.card:ℝ)+2*labelSum d x₀ C-(41/519+1/6670)*totalH d C

end TSP.Charged

section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

/-! Conditional assembly: the only remaining combinatorial cost input is
explicitly the per-pair payment. This is not the final graph-only theorem. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x z : E → ℝ) (hs : G.IsSimple) (hconnected : G.Connected) (root : V)
local notation "d" => scoredDFS G x hs hconnected root

open TSP.Charged
set_option maxHeartbeats 18000000
theorem weighted_budget (eligible : Finset (d).tree.Child) (hc : IsTwoVertexConnected G)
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
        -x ((d).treeEdge i.1)-preliminaryQIncrease d x i.1)
    (hdom : ∀ e, min (x₀ e) 1 ≤ x e)
    (hmU : ∀ i ∈ projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x, 0 ≤ m i)
    (pr : Projection d x₀ x z) (ho₀ : edgeSum x₀ Finset.univ = G.subtourLP)
    (hopt : edgeSum x Finset.univ = G.subtourLP) (δ : ℝ) (hδ : 0 ≤ δ)
    (loss : Cell d → ℝ)
    (htot : (∑ p ∈ a.internalMatchingPairs d (fixedGatePlan d x) x z C, loss p) ≤ (1/200:ℝ)*(∑ e, max (1-20000*x₀ e) 0))
    (hpair : ∀ p ∈ a.internalMatchingPairs d (fixedGatePlan d x) x z C,
      currentSelectedHeadCost d x z C owner rootStar R eligible T a.head p.1+
        currentSelectedHeadCost d x z C owner rootStar R eligible T a.head p.2-
        24*retainedSelectedResidual d x z a.head p.2+
        24*extendedResidualIncomingDebt d x z a.head
          (a.internalUnmatchedHeads d (fixedGatePlan d x) x z C)
          (a.internalMatchingTargets d (fixedGatePlan d x) x z C) p.1 + weightedFee d x p ≤
      refund d x z a (fixedCriticalHeads d x z eligible) T p.1.1 + (4+δ)*((((d).backGroup p.1.1).card : ℝ)+((d).backGroup p.2.1).card)+
        2*(flag d x₀ z p.1.1 + flag d x₀ z p.2.1)+
        (162/19)*(matchingPairCreditIndicator d a.head p : ℝ) + loss p) :
    actualCost d C owner rootStar R m a ≤ weightedAllowance d x₀ C + δ*G.subtourLP + (1/200:ℝ)*(∑ e, max (1-20000*x₀ e) 0) := by
  let P := fixedGatePlan d x
  let J := a.internalMatchingPairs d P x z C
  have hP := fixedGatePlan_tree d x
  have hJ : J ⊆ fixedMatchingStarPairs d x z C := Finset.filter_subset _ _
  have hledger := weighted_gain_canonical_extended_remaining_root_matching_budget G x z hs hconnected root eligible hc
    x₀ hx₀ hpositive t ht f hf hb a ha hcan hx hcap hz hzx heligible heligibleAll T hTS hT
    hn hprojection C owner ho rootStar hrootStar R Q hQ hrep hbacks m hm0 hm hmprojected
    hguarded hconn hloss hmpositive hconnectors hterminal
  have hroles := (a.full_role_weight_budget d hs hc x z hx hn hcap hprojection C P hP t ht f hf hb ha hcan
    (fun i => (((d).backGroup i.1).card : ℝ)) (fun _ => Nat.cast_nonneg _)).trans (sum_star_back_counts_real d)
  have hreb := refund_budget d C J hJ a (fixedCriticalHeads d x z eligible) T (fun i =>
    (fixed_projection_star_pack d hs hx hcap hn _ hprojection i).trans (sub_le_self _ (hx.1 _)))
  have hfee := weighted_fee_cover d hs hx hn hcap (winner_cap G x hs hconnected root hx hcap) pr C P a
  have hlabel := labels_budget d x₀ C J hJ
  have hback := mul_le_mul_of_nonneg_left (back_budget d hs hc hx₀ hpositive ho₀ C J hJ) hδ
  have hcredit := canonical_matching_adjacency_credit_real d hs hc P hP t ht f hf hb a ha hcan
    x z hz (fun e => (hzx e).trans (hcap e)) C (fixedCriticalHeads d x z eligible)
    (fun s => x ((d).treeEdge s)) (fun _ => hx.1 _)
    (fixed_projection_star_pack d hs hx hcap hn (allFullOverrideTargets d x) hprojection)
    (scoredDFS_small_projected_back G x z hs hconnected root hzx) J hJ
  have hpairs := Finset.sum_le_sum hpair
  have hbacks := fixedMatchingStarPair_family_sum d x z C J hJ
    (fun i => (((d).backGroup i.1).card : ℝ))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hpairs
  change (∑ i ∈ pairStarHeads d J, (((d).backGroup i.1).card : ℝ))=_ at hbacks
  have hguards : 0 ≤ ∑ i ∈ (projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x) \
      (a.paidLeafGuardHeads d P x ∪ (a.componentStarUnion d P (a.noPairLeafRoots d P x z C)).filter
        (fun i => i ∈ projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x)), m i :=
    Finset.sum_nonneg (fun i hi => hmU i (Finset.mem_sdiff.mp hi).1)
  try dsimp only at hledger
  change _ ≤ _ at hroles
  dsimp only [P,J,backs] at hroles hcredit hbacks hguards hlabel hfee hreb hback
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hledger hroles hbacks hlabel hback
  unfold actualCost weightedAllowance priceP excess
  rw [overage_eq d hcap]
  rw [hopt] at hledger
  unfold guardedNormalizedHeadCost at hledger
  linarith only [htot,hledger,hroles,hpairs,hbacks,hreb,hfee,hlabel,hback,hcredit,hguards]

end TSP.Improvements20261105

end
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x₀ x z : E → ℝ) (hs : G.IsSimple) (hconnected : G.Connected) (root : V)
section
local notation "d" => scoredDFS G x hs hconnected root


open TSP.Charged
set_option maxHeartbeats 7000000
theorem GeneralPairPaymentContext.weighted_aggregated
    (K : GeneralPairPaymentContext G x₀ x z hs hconnected root)
    (pr : Projection d x₀ x z) (ho₀ : edgeSum x₀ Finset.univ = G.subtourLP)
    (hopt : edgeSum x Finset.univ = G.subtourLP)
    :
    actualCost d K.C K.owner K.rootStar K.R K.m K.a ≤ weightedAllowance d x₀ K.C + (1/200:ℝ)*(∑ e, max (1-20000*x₀ e) 0) := by
  have hn : 2 ≤ Fintype.card V := by have hh := K.hc.1; omega
  have heligible : ∀ s ∈ generalEligibleHeads d x, ScoredStar d x s :=
    fun _ hs => (Finset.mem_filter.mp hs).2
  have heligibleAll : ∀ s, ScoredStar d x s → s ∈ generalEligibleHeads d x :=
    fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ s,hs⟩
  have hTS : generalRawCriticalHeads d x z K.a ⊆ fixedCriticalHeads d x z (generalEligibleHeads d x) :=
    Finset.filter_subset _ _
  have hT : ∀ s ∈ generalRawCriticalHeads d x z K.a,
      2 ≤ (K.a.componentHeads d (fixedGatePlan d x) (K.a.headComponent d (fixedGatePlan d x) s)).card :=
    fun _ hs => (Finset.mem_filter.mp hs).2
  have hm0 : ∀ i ∈ fixedZeroTerminalHeads d x, 0 ≤ K.m i := fun i hi =>
    K.hmU i (Finset.mem_union_left _ (fixedZeroTerminalHeads_subset_projected d x z K.hzx hi))
  have hm := original_zero_guard_payment_retained d x z K.hzx K.Q K.m K.hmprojected
  simpa only [zero_mul,add_zero] using! weighted_budget G x z hs hconnected root
    (generalEligibleHeads d x) K.hc x₀ K.hx₀ K.hpositive K.t K.ht K.f K.hf K.hb K.a K.ha K.hcan
    K.hx K.hcap K.hz K.hzx heligible heligibleAll (generalRawCriticalHeads d x z K.a) hTS hT hn
    K.hprojection K.C K.owner K.ho K.rootStar K.hrootStar K.R K.Q K.hQ K.hrep K.hbacks
    K.m hm0 hm K.hmprojected K.hguarded K.hconn K.hloss K.hmpositive K.hconnectors K.hterminal
    K.hdom K.hmU pr ho₀ hopt 0 le_rfl
    (fun p => if 0 < linkValue d x p.1.1 then shortfall ((d).backGroup p.1.1).card
      (1-x ((d).treeEdge p.1.1)-survivingExcess d x p.1.1) else 0)
    (K.weighted_total G x₀ x z hs hconnected root) (K.weighted_pair G x₀ x z hs hconnected root)
end
open Finset TSP.Charged
set_option maxHeartbeats 7000000
def WeightedBound : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
      (G : Graph V E), ∀ (hs : G.IsSimple) (hc : IsTwoVertexConnected G),
      (¬ ∀ v, G.intDegree Finset.univ v = 2) →
      ∀ x₀ x : E → ℝ, x₀ ∈ G.subtourPolytope.extremePoints ℝ → (∀ e, 0 < x₀ e) →
        edgeSum x₀ univ = G.subtourLP → ∀ (hx : G.SubtourFeasible x),
        (∀ e, 0 < x e ∧ x e ≤ 1) → edgeSum x univ = G.subtourLP →
        (∀ e, min (x₀ e) 1 ≤ x e) → ∃ r : V,
        let d := scoredDFS G x hs hc.2.1 r
        ∀ z, Projection d x₀ x z → ∀ (C : Cover d x z) (owner : E → Option d.StarIndex)
          (rootStar : d.StarIndex) (Y R Z : E ⊕ d.StarIndex → ℝ) (m : d.StarIndex → ℝ)
          (a : GatedDrops d) (hn : 2 ≤ Fintype.card V) (hb : ∀ e, x e ≤ 1),
          ValidOwner d.stars owner → d.centers rootStar = d.tree.root →
          Simultaneous d hx hn hb C owner rootStar Y R Z m a →
          actualCost d C owner rootStar R m a ≤ weightedAllowance d x₀ C + (1/200:ℝ)*(∑ e, max (1-20000*x₀ e) 0)


theorem weighted_assemble : WeightedBound := by
  intro V E _ _ _ _ G hs hc _ x₀ x hx₀ hpositive ho₀ hx hbox hopt hdom
  obtain ⟨root⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by have := hc.1; omega)
  refine ⟨root,?_⟩
  intro d z pr C owner rootStar Q R Z m a hn hcap ho hrootStar data
  obtain ⟨hA,hQ,hR,hZ,hrep,hbacks,hconnectors,hconn,ha,hflow,hmU,hmprojected,
    hmpositive,hsave,hloss,hguarded,hterminal,hZN,hcost⟩ := data
  let A := currentGuardedP d x z C owner rootStar
  let U := pqConnectorArm d x (415/2) (704/5) A R
  let W := pqDeficitArm d x (415/2) (704/5) A R
  let t := extendStarValue d (fun i => (max (U i) (W i)-W i)/48)
  have ht : ∀ v, 0 ≤ t v := by
    intro v
    dsimp only [t,extendStarValue]
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr (le_max_right _ _)) (by norm_num)
    · exact le_rfl
  obtain ⟨f,hf,hb,hcan⟩ := hflow
  let K : GeneralPairPaymentContext G x₀ x z hs hc.2.1 root := {
    hc := hc, hx₀ := hx₀, hpositive := hpositive, hx := hx, hcap := hcap, hdom := hdom,
    hz := fun e => (pr.box e).1, hzx := fun e => (pr.box e).2, htree := pr.tree,
    hprojection := pr.mass, hparts := pr.parts, C := C, owner := owner, ho := ho,
    rootStar := rootStar, hrootStar := hrootStar, Q := Q, R := R, Z := Z,
    hQ := hQ, hR := hR, hZ := hZ, hrep := hrep, hbacks := hbacks,
    hconnectors := hconnectors, hconn := hconn, a := a, ha := ha, t := t, ht := ht,
    f := f, hf := hf, hb := hb, hcan := hcan, m := m, hmU := hmU,
    hmprojected := hmprojected, hmpositive := hmpositive, hsave := hsave, hloss := hloss,
    hguarded := hguarded, hterminal := hterminal, hZN := hZN, hcost := hcost }
  exact K.weighted_aggregated G x₀ x z hs hc.2.1 root pr ho₀ hopt


end TSP.Improvements20261105
