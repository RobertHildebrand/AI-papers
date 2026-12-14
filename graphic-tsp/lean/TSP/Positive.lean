import TSP.FromLocal
import TSP.Improvements20261105.SelectedPositiveTargetNetPairCost
import TSP.Improvements20261105.SelectedGuardedTargetPairCost
import TSP.Improvements20261105.SelectedSourceAnyTargetCost
import TSP.Improvements20261105.CountOneCanonicalLoad

namespace TSP.Improvements20261105
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Classical Finset TSP.Charged
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x₀ x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
section
local notation "d" => scoredDFS G x hs hc root
variable (K : GeneralPairPaymentContext G x₀ x z hs hc root)
local notation "I₀" => fixedCriticalHeads d x z (generalEligibleHeads d x)
local notation "I₁" => generalRawCriticalHeads d x z K.a
local notation "L" => canonicalHeadLoad d (fixedGatePlan d x) x z I₀ I₁ (projectedOutgoingCoupon d x z)
local notation "D" => currentSelectedHeadCost d x z K.C K.owner K.rootStar K.R (generalEligibleHeads d x) I₁ K.a.head

noncomputable def GeneralPairPaymentContext.sourceArm (i : (d).tree.Child) : ℝ :=
  if K.a.head i = 0 then 60*(1-x ((d).treeEdge i)-survivingExcess d x i)
  else min 56 (24*(edgeSum z ((d).backGroup i)-1)+sharp_refinedIncidenceCharge d x z I₀ I₁ i)

noncomputable def GeneralPairPaymentContext.targetArm (p : Cell d) : ℝ :=
  if K.a.head p.2.1 = 0 ∨ ((d).backGroup p.2.1).card = 1 then 0
  else min 56 (24*(edgeSum z ((d).backGroup p.2.1)-1)+refinedIncidenceCharge d x z I₀ I₁ p.2.1 -
    (if 1 < edgeSum z ((d).backGroup p.2.1) then
      24*projectedOutgoingCoupon d x z p.2.1 + positiveMatchingTargetGain d x z p.1.1 p.2.1
     else guardedMatchingTargetGain d x z p.1.1 p.2.1))

local notation "S" => K.sourceArm G x₀ x z hs hc root
local notation "T" => K.targetArm G x₀ x z hs hc root

def GeneralPairPaymentContext.Numerical (δ : ℝ) (p : Cell d) : Prop :=
    (1+41/519)*linkValue d x p.1.1 + 24*(1-x ((d).treeEdge p.1.1)-survivingExcess d x p.1.1)
      + S p.1.1 + T p ≤
    (4+δ)*(backs d p.1.1 + backs d p.2.1) +
      2*(flag d x₀ z p.1.1 + flag d x₀ z p.2.1) +
      (162/19)*(matchingPairCreditIndicator d K.a.head p : ℝ)

theorem GeneralPairPaymentContext.source_arm_bound (i : (d).StarIndex)
    (hi : i.1 ∈ K.C.matching) (hpos : 0 < linkValue d x i.1)
    (hbit : K.a.head i.1 = 0 ∨ K.a.head i.1 = 1) :
    (if K.a.head i.1=0 then currentIncomingForceCharge d x z K.C i else 0)+
      (K.a.head i.1 : ℝ)*L i.1 ≤ S i.1 + refund d x z K.a I₀ I₁ i.1 := by
  have hn : 2 ≤ Fintype.card V := by have := K.hc.1; omega
  have hvp := (mem_filter.mp (K.C.link_subset hi)).2.2.1
  unfold GeneralPairPaymentContext.sourceArm refund GatedDrops.selectedHeads
  rcases hbit with h|h
  · have hnf : ¬HSourceFrozen d x z K.C i.1 := by
      rintro ⟨v,hh,hparent,_⟩
      have hv := surviving_incoming_complement d hs x K.hx _ v hparent hvp
      have hu : 0 ≤ outgoingBackMass d x i.1 := sum_nonneg fun e _ => K.hx.1 e
      unfold linkValue priceP priceQ at hpos
      linarith only [hv,(mem_filter.mp hh).2,K.hx.1 ((d).treeEdge i.1),hpos,hu]
    simpa [h] using! nonfrozen_incoming_force_bound d hs x z K.hx hn K.hcap K.hprojection K.C i hvp hnf
  · have hb := scoredDFS_uniform_canonical_load G x z hs hc root K.hx hn K.hcap K.hz K.hzx
      K.hprojection (generalEligibleHeads d x) I₁ i.1
    have hl := canonicalHeadLoad_le_uncouponed d (fixedGatePlan d x) x z K.hx.1 I₀ I₁
      (projectedOutgoingCoupon d x z) (projectedOutgoingCoupon_nonneg d x z K.hx.1 K.hcap K.hz) i.1
    have hd := sharp_discount d x z I₀ I₁ i.1
      ((fixed_projection_star_pack d hs K.hx K.hcap hn _ K.hprojection i.1).trans (sub_le_self _ (K.hx.1 _)))
    simp [h]
    rcases min_choice (56:ℝ) (24*(edgeSum z ((d).backGroup i.1)-1)+sharp_refinedIncidenceCharge d x z I₀ I₁ i.1) with he|he
    all_goals linarith only [hd,hl,hb,he]

theorem GeneralPairPaymentContext.pair_arms (p : Cell d)
    (hp : p ∈ K.a.internalMatchingPairs d (fixedGatePlan d x) x z K.C)
    (hpos : 0 < linkValue d x p.1.1) :
    D p.1 + D p.2 - 24*retainedSelectedResidual d x z K.a.head p.2 ≤
      linkValue d x p.1.1 + S p.1.1 + refund d x z K.a I₀ I₁ p.1.1 + T p := by
  have hn : 2 ≤ Fintype.card V := by have := K.hc.1; omega
  have hd := K.local_pair_data G x₀ x z hs hc root p hp
  have hY := K.Q_connector_values G x₀ x z hs hc root hn
  have hi := K.source_arm_bound G x₀ x z hs hc root p.1 hd.source hpos hd.source_binary
  have hr := retainedSelectedResidual_nonnegative d x z K.a.head p.2
  unfold linkValue priceP priceQ
  unfold GeneralPairPaymentContext.targetArm
  rcases hd.target_binary with hj|hj
  · rw [if_pos (Or.inl hj)]
    rcases hd.source_binary with hi0|hi1
    · have hnf : ¬HSourceFrozen d x z K.C p.1.1 := by
        rintro ⟨v,hh,hparent,_⟩
        have hv := surviving_incoming_complement d hs x K.hx _ v hparent
          (mem_filter.mp (K.C.link_subset hd.source)).2.2.1
        have hu : 0 ≤ outgoingBackMass d x p.1.1 := sum_nonneg fun e _ => K.hx.1 e
        unfold linkValue priceP priceQ at hpos
        linarith only [hv,(mem_filter.mp hh).2,K.hx.1 ((d).treeEdge p.1.1),hpos,hu]
      have hf := current_projected_nonfrozen_pair_cost d hs x z K.hx hn K.hcap K.hprojection K.C K.owner K.ho K.rootStar K.hrootStar K.Q K.R hY K.hconn K.hrep K.hbacks
          K.hloss K.hterminal K.hguarded p.1 p.2 hd.source hd.target hnf
      simp only [currentSelectedHeadCost,jointHeadTerm,GeneralPairPaymentContext.sourceArm,refund,
        GatedDrops.selectedHeads,mem_filter,mem_univ,true_and,hi0,hj,Int.cast_zero,zero_mul,
        zero_add,sub_zero,one_mul,add_zero,if_true,zero_ne_one,if_false]
      linarith only [hf,hr]
    · have h := scoredDFS_selected_source_matching_any_target G x z hs hc root K.hx hn K.hcap K.hz K.hzx K.hprojection K.C K.owner K.ho K.rootStar K.hrootStar K.Q K.R hY K.hconn K.hrep K.hbacks
          K.hloss K.hterminal K.hguarded
          (generalEligibleHeads d x) I₁ K.a.head p.1 p.2 hd.source hd.target hi1 hd.target_binary
      simp only [hi1,hj,Int.cast_zero,Int.cast_one,one_mul,zero_mul,one_ne_zero,if_false] at h hi
      linarith only [h,hr,hi]
  · have hg := scoredDFS_selected_guarded_target_pair_cost G x z hs hc root K.hx hn K.hcap K.hz K.hzx K.hprojection K.C K.owner K.ho K.rootStar K.hrootStar K.Q K.R hY K.hconn K.hrep K.hbacks
          K.hloss K.hterminal K.hguarded
          (generalEligibleHeads d x) I₁ K.a.head p.1 p.2 hd.source hd.target hd.source_binary hj
    have hg0 := guardedMatchingTargetGain_nonnegative d x z p.1.1 p.2.1
    by_cases h1 : ((d).backGroup p.2.1).card = 1
    · rw [if_pos (Or.inr h1)]
      have h := count_one_canonical_load d x z K.hx.1 K.hcap K.hz K.hzx (generalEligibleHeads d x) I₁ p.2.1 h1
      linarith only [hg,hg0,hr,hi,h]
    rw [if_neg (not_or.mpr ⟨by omega,h1⟩),← sub_le_iff_le_add']
    apply le_min
    · have h := scoredDFS_uniform_canonical_load G x z hs hc root K.hx hn K.hcap K.hz K.hzx
        K.hprojection (generalEligibleHeads d x) I₁ p.2.1
      linarith only [hg,hg0,hr,hi,h]
    split
    · rename_i hpos'
      have h := scoredDFS_selected_positive_target_net_pair_cost G x z hs hc root K.hx hn K.hcap K.hz K.hzx K.hprojection K.C K.owner K.ho K.rootStar K.hrootStar K.Q K.R hY K.hconn K.hrep K.hbacks
          K.hloss K.hterminal K.hguarded
          (generalEligibleHeads d x) I₁ K.a.head p.1 p.2 hd.source hd.target hd.source_binary hj hpos'
      linarith only [h,hi]
    · have h := canonicalHeadLoad_le_uncouponed d (fixedGatePlan d x) x z K.hx.1 I₀ I₁
        (projectedOutgoingCoupon d x z) (projectedOutgoingCoupon_nonneg d x z K.hx.1 K.hcap K.hz) p.2.1
      linarith only [hg,hr,hi,h]

theorem GeneralPairPaymentContext.from_numeric (δ : ℝ) (p : Cell d)
    (hp : p ∈ K.a.internalMatchingPairs d (fixedGatePlan d x) x z K.C)
    (hpos : 0 < linkValue d x p.1.1) (h : K.Numerical G x₀ x z hs hc root δ p) :
    K.Augmented G x₀ x z hs hc root δ p := by
  have harm := K.pair_arms G x₀ x z hs hc root p hp hpos
  have hd := (K.local_pair_data G x₀ x z hs hc root p hp).debt_cap.trans (min_le_left _ _)
  unfold GeneralPairPaymentContext.pairDebt at hd
  unfold GeneralPairPaymentContext.Augmented fee weight
  rw [max_eq_left hpos.le]
  unfold GeneralPairPaymentContext.Numerical backs at h
  linarith only [harm,hd,h]
end
end TSP.Improvements20261105
