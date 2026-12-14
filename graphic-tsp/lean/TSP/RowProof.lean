import TSP.Arithmetic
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
include K in
theorem GeneralPairPaymentContext.row_parts (v : (d).tree.Child) :
    rowPart ((d).backGroup v) z (x ((d).treeEdge v)) (starMaximum d x v) (flag d x₀ z v) := by
  constructor
  · unfold flag
    split <;> norm_num
  intro hlt hmass
  have hp : PartitionableVertex G x₀ ((d).tree.parent v) := by
    by_contra h
    have hmark : marked d x₀ z v := ⟨hmass,h⟩
    rw [flag,if_pos hmark] at hlt
    exact lt_irrefl _ hlt
  have hg := K.hparts v hmass hp
  constructor
  · exact unitPartCapacities_star_even_bound d hs x z K.hx.1 K.hz K.hzx K.htree v hg
  · intro μ hμ
    exact part_ramp_small d hs K.hz K.htree v hmass hg _ _ _ μ hμ le_rfl
      (fun e he => (K.hzx e).trans (le_finiteMaximum x (mem_sdiff.mp he).1)) le_rfl

theorem GeneralPairPaymentContext.source_rule (p : Cell d)
    (hp : p ∈ K.a.internalMatchingPairs d (fixedGatePlan d x) x z K.C)
    (ht : 6 ≤ ((d).backGroup p.1.1).card) :
    sourceRule ((d).backGroup p.1.1) z (x ((d).treeEdge p.1.1)) (outgoingBackMass d x p.1.1)
      (starMaximum d x p.1.1) (1-x ((d).treeEdge p.1.1)-survivingExcess d x p.1.1)
      (sharp_refinedIncidenceCharge d x z I₀ I₁ p.1.1) (K.a.head p.1.1) (K.a.head p.2.1) := by
  have hd := K.local_pair_data G x₀ x z hs hc root p hp
  have hn : 2 ≤ Fintype.card V := by have := K.hc.1; omega
  have he := fixed_projected_excess_eq d hs x z K.hx hn _ K.hprojection p.1.1
  rw [max_eq_left (sub_nonneg.mpr hd.source_positive.le)] at he
  have hcap := (fixed_projection_star_pack d hs K.hx K.hcap hn _ K.hprojection p.1.1).trans (sub_le_self _ (K.hx.1 _))
  have hsbound := sharp_discount d x z I₀ I₁ p.1.1 hcap
  by_cases hsc : ScoredStar d x p.1.1
  · right
    refine ⟨hsc.2.1,hsc.2.2.1,hsc.2.2.2.2.1,hsc.2.2.2.2.2,
      scoredDFS_maximum_le_benchmark G x hs hc root K.hx.1 K.hcap _ hsc, ?_, ?_⟩
    · intro hi hj
      exact hsbound.trans ((K.both_selected_raw_incidence G x₀ x z hs hc root p hp hi hj).1 hsc)
    · change _ ≤ sharp_clippedCriticalIncidence d x z p.1.1
      unfold sharp_refinedIncidenceCharge
      by_cases hmem : p.1.1 ∈ I₀
      · rw [if_pos hmem]
        split
        · exact le_max_left _ _
        · exact le_rfl
      rw [if_neg hmem]
      have hbad : noncriticalIncidence d z p.1.1 < clippedCriticalIncidence d x z p.1.1 :=
        lt_of_not_ge (fun h => hmem (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsc⟩, h⟩))
      have hn0 := noncriticalIncidence_nonneg d z p.1.1 (by omega)
      rcases lt_max_iff.mp hbad with h|h
      · exact h.le.trans (le_max_left _ _)
      · linarith only [h,hn0,hcap]
  · left
    refine ⟨scoredDFS_unscored_maximum G x hs hc root _ hsc, ?_, hsbound.trans
      (refined_fixed_incidence_le_noncritical d x z (generalEligibleHeads d x) I₁ _)⟩
    intro ht25
    rcases scoredDFS_positive_greedy_gate_complement G x z hs hc root K.hx hn K.hprojection p.1.1
      (mem_filter.mp (K.C.link_subset hd.source)).2.1 hsc hd.source_positive (by omega) ht25 with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by linarith only [h,he]))

theorem GeneralPairPaymentContext.of_arithmetic (δ : ℝ) (hr : Arithmetic δ) (p : Cell d)
    (hp : p ∈ K.a.internalMatchingPairs d (fixedGatePlan d x) x z K.C)
    (hpos : 0 < linkValue d x p.1.1) :
    K.Numerical G x₀ x z hs hc root δ p := by
  have hd := K.local_pair_data G x₀ x z hs hc root p hp
  have hn : 2 ≤ Fintype.card V := by have := K.hc.1; omega
  have ht := positive_needs_six d hs K.hx K.hcap (winner_cap G x hs hc root K.hx K.hcap) p.1.1
    (K.C.link_subset hd.source) hpos
  have he := fixed_projected_excess_eq d hs x z K.hx hn _ K.hprojection p.1.1
  rw [max_eq_left (sub_nonneg.mpr hd.source_positive.le)] at he
  have htar : targetRule ((d).backGroup p.2.1).card (x ((d).treeEdge p.1.1)) (x ((d).treeEdge p.2.1))
      (outgoingBackMass d x p.2.1) (starMaximum d x p.2.1) := by
    by_cases hsc : ScoredStar d x p.2.1
    · have ho := hsc.2
      rw [starIncoming_eq_parent d x _ _ hd.parent] at ho
      exact Or.inr ⟨ho, scoredDFS_maximum_le_benchmark G x hs hc root K.hx.1 K.hcap _ hsc⟩
    · exact Or.inl (scoredDFS_unscored_maximum G x hs hc root _ hsc)
  have htree (v : (d).tree.Child) : x ((d).treeEdge v) ≤ starMaximum d x v :=
    le_finiteMaximum x (((d).mem_group v _).mpr ((d).anchor_treeEdge v))
  have hback (v : (d).tree.Child) : ∀ f ∈ (d).backGroup v, 0 ≤ z f ∧ z f ≤ starMaximum d x v :=
    fun f hf => ⟨K.hz _, (K.hzx f).trans (le_finiteMaximum x (mem_sdiff.mp hf).1)⟩
  have hout (v : (d).tree.Child) : 0 ≤ outgoingBackMass d x v := sum_nonneg fun e _ => K.hx.1 e
  have hgap := hd.debt_nonneg.trans (hd.debt_cap.trans (min_le_left _ _))
  have hlink : linkValue d x p.1.1 = (415/2)*(survivingExcess d x p.1.1-outgoingBackMass d x p.1.1)-704/5 := by
    unfold linkValue priceP priceQ
    ring
  rw [hlink] at hpos
  have h := hr E _ _ z _ _ _ _ _ _ _ _ (refinedIncidenceCharge d x z I₀ I₁ p.2.1) _ _ _ _
    ht hd.target_count hd.source_binary hd.target_binary (K.hx.1 _) (hout _) (K.hx.1 _) (hout _)
    (sub_nonneg.mp hgap) hpos (htree _) (starMaximum_le_one d K.hcap _) (htree _) (starMaximum_le_one d K.hcap _)
    (hback _) (hback _) he hd.mass_identity (K.row_parts G x₀ x z hs hc root _) (K.row_parts G x₀ x z hs hc root _)
    (K.source_rule G x₀ x z hs hc root p hp ht) htar
    (refined_fixed_incidence_le_noncritical d x z (generalEligibleHeads d x) I₁ p.2.1)
  unfold GeneralPairPaymentContext.Numerical GeneralPairPaymentContext.sourceArm
    GeneralPairPaymentContext.targetArm backs matchingPairCreditIndicator
  rw [hlink]
  by_cases hm : 1 < edgeSum z ((d).backGroup p.2.1)
  all_goals
    simp only [edgeSum] at hm
    simp only [rowTarget,savingTerm,forceLoss,guardedMatchingTargetGain,positiveMatchingTargetGain,
      targetForceSlack,projectedOutgoingCoupon,basicOutgoingCoupon,sub_zero,edgeSum,hm,if_true,if_false] at h ⊢
    exact h
end
end TSP.Improvements20261105
