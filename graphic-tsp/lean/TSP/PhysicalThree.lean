import TSP.Improvements20261105.PhysicalPQZAccounting
import TSP.Raw
import TSP.SharpGlue

/- The three-point construction follows GST ProjectedGuardedPQZConstruction,
   PhysicalRoleNormalization and PhysicalTourOfRoleBudget.  We keep the full
   matching and all the simultaneous data. No role bound is assumed here. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 4500000
namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

def Simultaneous (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V) (hcap : ∀ e, x e ≤ 1)
    (C : Cover d x z) (owner : E → Option d.StarIndex) (rootStar : d.StarIndex)
    (Y R Z : E ⊕ d.StarIndex → ℝ) (m : d.StarIndex → ℝ) (a : GatedDrops d) : Prop :=
      let A := currentGuardedP d x z C owner rootStar
      let U := pqConnectorArm d x (415/2) (704/5) A R
      let W := pqDeficitArm d x (415/2) (704/5) A R
      let t := extendStarValue d (fun i => (max (U i) (W i)-W i)/48)
      A ∈ projectedFrameworkTwo G d.centers owner ∧
      Y ∈ projectedFrameworkTwo G d.centers owner ∧
      R ∈ projectedFrameworkTwo G d.centers owner ∧
      Z ∈ projectedFrameworkTwo G d.centers owner ∧
      (∀ c, Y (.inl (d.treeEdge c)) = x (d.treeEdge c)/2+
        fixedQIncrease d x (fixedPositiveTerminalChildren d x) c) ∧
      (∀ e ∈ d.backEdges, Y (.inl e) = 1-x e/2) ∧
      (∀ i, R (.inr i) = Y (.inr i)) ∧
      FixedQConnectorValues d x hx hn hcap R ∧
      a.Admissible d (fixedGatePlan d x) ∧
      (∃ f : GatedArc d → ℝ,
        Chapter06.Balanced (gatedNetwork d (fixedGatePlan d x)) f ∧
        RealFlowBounds (gatedLower d (fixedGatePlan d x)) (gatedAugmentedUpper d (fixedGatePlan d x) t) f ∧
        CanonicalGatedFor d (fixedGatePlan d x) t f (a.potential d (fixedGatePlan d x))) ∧
      (∀ i ∈ projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x, 0 ≤ m i) ∧
      (∀ i ∈ projectedZeroTerminalHeads d z,
        (15/88 : ℝ)*max (terminalSubtreeGuardValue d x i.1-
          max (x (d.treeEdge i.1)-projectedZeroGuardCapacity d x z Y i) 0) 0 ≤ m i) ∧
      (∀ i ∈ fixedPositiveTerminalHeads d x,
        m i = (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1) ∧
      edgeSum R (nonremovableRepresentatives d.stars) ≤
        edgeSum x (Finset.univ \ removableEdges d.stars)/2-
        ((∑ i ∈ projectedZeroTerminalHeads d z, m i)+(∑ i ∈ fixedPositiveTerminalHeads d x, m i)) ∧
      (∀ i, edgeSum Y (starRepresentatives d.stars i)-edgeSum R (starRepresentatives d.stars i) ≤
        (15/44 : ℝ)*(if i ∈ projectedZeroTerminalHeads d z then projectedZeroGuardCapacity d x z Y i else 0)+
        2*(if i ∈ fixedPositiveTerminalHeads d x then (15/88 : ℝ)*terminalSubtreeGuardValue d x i.1 else 0)) ∧
      (∀ i, edgeSum z (d.backGroup i.1) ≤ 1 →
        max (R (.inr i)-edgeSum x (d.stars i)/2)
          ((d.stars i).card-1-edgeSum R (starRepresentatives d.stars i)-edgeSum x (d.stars i)/2) ≤
            -zeroQCredit d x Y i) ∧
      (∀ i ∈ fixedPositiveTerminalHeads d x,
        (d.stars i).card-1-edgeSum R (starRepresentatives d.stars i)-edgeSum x (d.stars i)/2 ≤
          -x (d.treeEdge i.1)-preliminaryQIncrease d x i.1) ∧
      edgeSum Z (nonremovableRepresentatives d.stars) = ((Finset.univ \ removableEdges d.stars).card : ℝ)/3 ∧
      (∑ i : d.StarIndex,
        max (U i+72*(Z (.inr i)-gatedArmBase d i.1))
          (W i+72*((d.stars i).card-1-edgeSum Z (starRepresentatives d.stars i)-gatedArmBase d i.1))) ≤
      (∑ i : d.StarIndex, jointHeadTerm (U i) (W i) (a.head i.1 : ℝ)) +
        48*a.value d (fixedGatePlan d x) (fun _ => 0)

theorem star_reserve (hs : G.IsSimple) (x : E → ℝ)
    (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V) :
    (∑ i : d.StarIndex, fixedProjectionCharge d x (allFullOverrideTargets d x) i.1) ≤
      2*(edgeSum x Finset.univ-Fintype.card V) := by
  have hp := fixedProjection_total_budget d hs hx hn (allFullOverrideTargets d x)
    (allFullOverrideTargets_valid d x)
  let S : Finset d.tree.Child := Finset.univ.image (fun i : d.StarIndex => i.1)
  have hsum : (∑ s ∈ S, fixedProjectionCharge d x (allFullOverrideTargets d x) s)=
      ∑ i : d.StarIndex, fixedProjectionCharge d x (allFullOverrideTargets d x) i.1 :=
    Finset.sum_image (fun i _ j _ he => Subtype.ext he)
  rw [← hsum]
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_) hp
  intro s _ _
  exact (Manuscript20261020.tau_nonneg _ _).trans (le_max_left _ _)


noncomputable def actualCost (C : Cover d x z) (owner : E → Option d.StarIndex)
    (rootStar : d.StarIndex) (R : E ⊕ d.StarIndex → ℝ) (m : d.StarIndex → ℝ) (a : GatedDrops d) : ℝ :=
  let A := currentGuardedP d x z C owner rootStar
  let U := pqConnectorArm d x (415/2) (704/5) A R
  let W := pqDeficitArm d x (415/2) (704/5) A R
  (∑ i : d.StarIndex, (jointHeadTerm (U i) (W i) (a.head i.1 : ℝ) -
        (415/2 : ℝ)*fixedProjectionCharge d x (allFullOverrideTargets d x) i.1)) +
    48*a.value d (fixedGatePlan d x) (fun _ => 0) -
    (704/5)*(∑ i ∈ projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x, m i)

theorem physical_three (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V) (hcap : ∀ e, x e ≤ 1)
    (ho : edgeSum x univ = G.subtourLP) (pr : Projection d x₀ x z)
    (owner : E → Option d.StarIndex) (hv : ValidOwner d.stars owner)
    (rootStar : d.StarIndex) (hr : d.centers rootStar = d.tree.root) :
    ∃ (C : Cover d x z) (Y R Z : E ⊕ d.StarIndex → ℝ) (m : d.StarIndex → ℝ) (a : GatedDrops d),
      Simultaneous d hx hn hcap C owner rootStar Y R Z m a ∧
      (10481/30)*(G.tsp:ℝ) ≤ (4*(10481/30)/3+priceQ/9)*(Fintype.card V:ℝ) +
        priceQ*excess G/3 - 2*(priceP+priceQ+48)/3 +
        (2/3)*(actualCost d C owner rootStar R m a-priceP+415*excess G) := by
  obtain ⟨C,Y,R,Z,m,a,h⟩ := exists_current_projected_guarded_PQZ d hs hc x z hx hn hcap pr.mass owner hv rootStar hr
  refine ⟨C,Y,R,Z,m,a,h,?_⟩
  obtain ⟨hA,_,hR,hZ,_,_,_,_,_,_,hm,_,_,hsave,_,_,_,hZN,hcost⟩ := h
  let A := currentGuardedP d x z C owner rootStar
  let mix := physicalPQZMix A R Z
  let guard := ∑ i ∈ projectedZeroTerminalHeads d z ∪ fixedPositiveTerminalHeads d x, m i
  have hRN : edgeSum R (nonremovableRepresentatives d.stars) ≤
      edgeSum x (univ \ removableEdges d.stars)/2-guard := by
    have hi : 0 ≤ ∑ i ∈ projectedZeroTerminalHeads d z ∩ fixedPositiveTerminalHeads d x, m i :=
      sum_nonneg (fun i hi => hm i (mem_union_left _ (mem_inter.mp hi).1))
    have he : guard+(∑ i ∈ projectedZeroTerminalHeads d z ∩ fixedPositiveTerminalHeads d x, m i)=
      (∑ i ∈ projectedZeroTerminalHeads d z, m i)+(∑ i ∈ fixedPositiveTerminalHeads d x, m i) :=
        sum_union_inter
    linarith only [hi,he,hsave]
  have hmixed := physicalPQZMix_feasible d owner A R Z hA hR hZ
  have hcompleted := completeRewardLoops_feasible edmondsJohnson_proved G d.stars d.centers owner hs
    d.dfs_removable_system hv hmixed
  have ht := frameworkTwo_tsp_bound G d.stars d.centers owner hs d.dfs_removable_system hv hcompleted
  have hphys := physicalPQZ_accounting d hc rootStar hr x A R Z guard _
    (currentGuardedP_nonremovable d x z C owner rootStar) hRN hZN hcost
  change (G.tsp : ℝ) ≤ certificate d.stars (completeRewardLoops d.stars mix) at ht
  change (10481/30 : ℝ)*certificate d.stars (completeRewardLoops d.stars mix) ≤ _ at hphys
  have hp := star_reserve d hs x hx hn
  simp only [actualCost, sum_sub_distrib, ← mul_sum, priceP, priceQ, excess]
  unfold guard at hphys
  rw [ho] at hp hphys
  linarith only [hp,hphys,ht]

#print axioms physical_three
end TSP.Charged
