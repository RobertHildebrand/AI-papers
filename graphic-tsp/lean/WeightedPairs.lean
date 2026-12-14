import TSP.GraphicBound
import TSP.Stability

namespace TSP.Charged
open Improvements20261105 ScoredParameters Finset Classical
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

/-- Only the eleven-back source can require a payment. -/
noncomputable def shortfall (k : ℕ) (g : ℝ) : ℝ :=
  if k=11 then 1/200*max (1-20000*g) 0 else 0

theorem shortfall_nonneg (k : ℕ) (g : ℝ) : 0 ≤ shortfall k g := by
  unfold shortfall
  split <;> positivity

def MarginRows : Prop :=
  ∀ (E : Type) (A : Finset E) (z : E → ℝ) (q o e M I b : ℝ) (i : ℤ),
    6 ≤ A.card → A.card ≤ 59 → (i = 0 ∨ i = 1) →
    0 ≤ q → 0 ≤ o → e ≤ 1-q → 0 < (415/2)*(e-o)-704/5 →
    q ≤ M → M ≤ 1 → (∀ f ∈ A, 0 ≤ z f ∧ z f ≤ M) →
    (∑ f ∈ A, z f) - 1 = e → rowPart A z q M b →
    sourceRule A z q o M (1-q-e) I i 1 →
    0 ≤ (roomLeft 0 A.card q o e I b i - 1/100) ∧
      ∀ (B : Finset E) (y u N J c : ℝ),
        2 ≤ B.card → B.card ≤ 15 → 0 ≤ y → 0 ≤ u → y ≤ N → N ≤ 1 →
        (∀ f ∈ B, 0 ≤ z f ∧ z f ≤ N) → q+o+y+(∑ f ∈ B, z f) = 2 →
        rowPart B z y N c → targetRule B.card q y u N → J ≤ mixedBound B z →
        rowTarget q o e y u (∑ f ∈ B, z f) J 1 B.card ≤
          (roomLeft 0 A.card q o e I b i - 1/100) + (4+0)*((B.card:ℝ)-1) + 2*c +
            (162/19)*((if i=1 ∧ 3 ≤ B.card then 1 else 0 : ℕ) : ℝ)

theorem margin_rows : MarginRows := by
  intro E A z q o e M I b i ht ht' hi hq ho he hp hM hM' ha heq hpa hs
  have hmass : (∑ f ∈ A,z f) = 1+e := by linarith only [heq]
  have hpack := pack_of_part A z ha hpa
  rw [hmass] at hpack
  have hsc : SourceCase A.card q o e M I b i := by
    rcases hs with ⟨hg,hgate,hI⟩|⟨_,h25,hlo,hhi,hbm,hI,_⟩
    · exact Or.inl ⟨hg,hgate,hmass ▸ mix_of_part A z ha hpa hI⟩
    · refine Or.inr ⟨h25,hlo,hhi,hbm.trans benchmark_le_uncapped,?_⟩
      intro hi1
      rw [← hmass]
      exact raw_mono benchmark_le_uncapped (raw_of_part A z ha hbm (hI hi1 rfl))
  obtain ⟨hl,hr⟩ := box_margin A.card q o e M I b i ht ht' hi hq ho he hp hM hM' hpack hsc
  refine ⟨hl,?_⟩
  intro B y u N J c hr2 hr15 hy hu hyN hN hb hid hpb htarg hJ
  have hid' : (∑ f ∈ B,z f) = 2-(q+o)-y := by linarith only [hid]
  have htar := hr B.card y u N J c hr2 hr15 hy hu hyN hN
  rw [← hid'] at htar
  exact htar (pack_of_part B z hb hpb) htarg (mix_of_part B z hb hpb hJ)

def WeightedArithmetic : Prop :=
  ∀ (E : Type) (A B : Finset E) (z : E → ℝ)
    (q o e y u M N I J b c : ℝ) (i j : ℤ),
    6 ≤ A.card → 1 ≤ B.card → (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
    0 ≤ q → 0 ≤ o → 0 ≤ y → 0 ≤ u → e ≤ 1-q →
    0 < (415/2)*(e-o)-704/5 →
    q ≤ M → M ≤ 1 → y ≤ N → N ≤ 1 →
    (∀ f ∈ A, 0 ≤ z f ∧ z f ≤ M) → (∀ f ∈ B, 0 ≤ z f ∧ z f ≤ N) →
    (∑ f ∈ A, z f) - 1 = e → q+o+y+(∑ f ∈ B, z f) = 2 →
    rowPart A z q M b → rowPart B z y N c →
    sourceRule A z q o M (1-q-e) I i j → targetRule B.card q y u N → J ≤ mixedBound B z →
    (1+41/519+1/6670)*((415/2)*(e-o)-704/5) + 24*(1-q-e) +
      (if i=0 then 60*(1-q-e) else min 56 (24*((∑ f ∈ A, z f)-1)+I)) +
      rowTarget q o e y u (∑ f ∈ B, z f) J j B.card ≤
    (4+0)*((A.card:ℝ)+B.card) + 2*(b+c) +
      (162/19)*((if i=1 ∧ j=1 ∧ 3 ≤ A.card ∧ 3 ≤ B.card then 1 else 0 : ℕ) : ℝ) +
      shortfall A.card (1-q-e)

theorem weighted_arithmetic : WeightedArithmetic := by
  have h := margin_rows
  intro E A B z q o e y u M N I J b c i j ht hr hi hj hq ho hy hu he hp hqM hM hyN hN
    ha hb heq hid hpa hpb hs htarg hJ
  have hb0 := hpa.1
  have hc0 := hpb.1
  have hr' : (1:ℝ) ≤ B.card := by exact_mod_cast hr
  have hδ' := shortfall_nonneg A.card (1-q-e)
  have hF : ((415/2)*(e-o)-704/5)/6670 ≤ 1/100 := by linarith only [hq,ho,he]
  have hcredit : 0 ≤ (162/19:ℝ)*((if i=1 ∧ j=1 ∧ 3 ≤ A.card ∧ 3 ≤ B.card then 1 else 0 : ℕ) : ℝ) := by positivity
  have ht56 : rowTarget q o e y u (∑ f ∈ B, z f) J j B.card ≤ 56 := by
    unfold rowTarget
    split
    · norm_num
    · exact min_le_left _ _
  by_cases hbig : 60 ≤ A.card
  · have ht' : (60:ℝ) ≤ A.card := by exact_mod_cast hbig
    have hs56 : (if i=0 then 60*(1-q-e) else min 56 (24*((∑ f ∈ A, z f)-1)+I)) ≤ 56 := by
      split
      · linarith only [hp,hq,ho]
      · exact min_le_left _ _
    linarith only [ht',hr',hb0,hc0,hδ',hcredit,ht56,hs56,hp,hq,ho,he]
  by_cases hraw : sourceRule A z q o M (1-q-e) I i 1
  · obtain ⟨hroom,htest⟩ := h E A z q o e M I b i ht (by omega) hi hq ho he hp hqM hM ha heq hpa hraw
    have hpaid : rowTarget q o e y u (∑ f ∈ B, z f) J j B.card ≤
          (roomLeft 0 A.card q o e I b i - 1/100) + (4+0)*((B.card:ℝ)-1) + 2*c +
            (162/19)*((if i=1 ∧ j=1 ∧ 3 ≤ A.card ∧ 3 ≤ B.card then 1 else 0 : ℕ) : ℝ) := by
      have hδr := mul_nonneg (show (0:ℝ) ≤ 0 by norm_num) (sub_nonneg.mpr hr')
      by_cases hzero : j=0 ∨ B.card = 1
      · rw [rowTarget, ite_eq_left hzero]
        linarith only [hr',hδr,hroom,hc0,hcredit]
      by_cases hrg : 16 ≤ B.card
      · have hr16 : (16:ℝ) ≤ B.card := by exact_mod_cast hrg
        linarith only [hr16,hδr,hroom,hc0,hcredit,ht56]
      have hj1 : j = 1 := by omega
      have ht3 : 3 ≤ A.card := by omega
      simp only [hj1,ht3,true_and]
      exact htest B y u N J c (by omega) (by omega) hy hu hyN hN hb hid hpb htarg hJ
    unfold roomLeft at hpaid
    by_cases hi0 : i=0
    · rw [ite_eq_left hi0] at hpaid ⊢
      linarith only [hpaid,hF,hδ']
    rw [ite_eq_right hi0] at hpaid ⊢
    linarith only [hpaid,hF,hδ',heq,min_le_right (56:ℝ) (24*((∑ f ∈ A, z f)-1)+I)]
  have hj0 : j=0 := hj.resolve_right (fun hj1 => hraw (hj1 ▸ hs))
  rcases hs with hgreedy|⟨h4,h25,hlo,hhi,hbm,_,hmax⟩
  · exact (hraw (Or.inl hgreedy)).elim
  have hi1 : i=1 := by
    by_contra hi'
    exact hraw (Or.inr ⟨h4,h25,hlo,hhi,hbm,fun he' => (hi' he').elim,hmax⟩)
  have hclip := (le_max_iff.mp hmax).resolve_left (fun hI =>
    hraw (Or.inr ⟨h4,h25,hlo,hhi,hbm,fun _ _ => hI,hmax⟩))
  have hc : coefficient A.card ≤ 57/100 := by unfold coefficient; split_ifs <;> norm_num
  have hm : M ≤ q+57/100*o :=
    (hbm.trans benchmark_le_uncapped).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc ho))
  have hpack : (∑ f ∈ A, z f) ≤ (A.card:ℝ)*(q+57/100*o) := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=A) (fun f hf => (ha f hf).2.trans hm)
  have hg := sub_nonneg.mpr he
  have hh : 2-q-(1-q-e) ≤ (A.card:ℝ)*(q+57/100*o) := by linarith only [heq,hpack]
  have hch := clipped_stability A.card ht h25 (q:=q) (g:=1-q-e) ho hg hh
  have hbonus : ((415/2)*(e-o)-704/5)/6670 ≤ 100*(1-q-e) +
      (if A.card=11 then 0 else 3/10) + shortfall A.card (1-q-e) := by
    by_cases hk : A.card=11
    · rw [shortfall,ite_eq_left hk,ite_eq_left hk,add_zero]
      rw [hk] at hh
      push_cast at hh
      exact exceptional_charge le_rfl hg ho hh (by ring)
    · rw [ite_eq_right hk]
      linarith only [hF,hg,hδ']
  rw [rowTarget,ite_eq_left (Or.inl hj0), ite_eq_right (show i ≠ 0 by omega)]
  linarith only [hch,hbonus,hh,ho,hclip,heq,hr',hcredit,hb0,hc0,min_le_right (56:ℝ) (24*((∑ f ∈ A, z f)-1)+I)]
end TSP.Charged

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

local notation "S" => K.sourceArm G x₀ x z hs hc root
local notation "T" => K.targetArm G x₀ x z hs hc root

def GeneralPairPaymentContext.WeightedNumerical (p : Cell d) : Prop :=
    (1+41/519+1/6670)*linkValue d x p.1.1 + 24*(1-x ((d).treeEdge p.1.1)-survivingExcess d x p.1.1)
      + S p.1.1 + T p ≤
    (4+0)*(backs d p.1.1 + backs d p.2.1) +
      2*(flag d x₀ z p.1.1 + flag d x₀ z p.2.1) +
      (162/19)*(matchingPairCreditIndicator d K.a.head p : ℝ) +
      shortfall ((d).backGroup p.1.1).card (1-x ((d).treeEdge p.1.1)-survivingExcess d x p.1.1)

theorem GeneralPairPaymentContext.weighted_numerical (p : Cell d)
    (hp : p ∈ K.a.internalMatchingPairs d (fixedGatePlan d x) x z K.C)
    (hpos : 0 < linkValue d x p.1.1) :
    K.WeightedNumerical G x₀ x z hs hc root p := by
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
  have h := weighted_arithmetic E _ _ z _ _ _ _ _ _ _ _ (refinedIncidenceCharge d x z I₀ I₁ p.2.1) _ _ _ _
    ht hd.target_count hd.source_binary hd.target_binary (K.hx.1 _) (hout _) (K.hx.1 _) (hout _)
    (sub_nonneg.mp hgap) hpos (htree _) (starMaximum_le_one d K.hcap _) (htree _) (starMaximum_le_one d K.hcap _)
    (hback _) (hback _) he hd.mass_identity (K.row_parts G x₀ x z hs hc root _) (K.row_parts G x₀ x z hs hc root _)
    (K.source_rule G x₀ x z hs hc root p hp ht) htar
    (refined_fixed_incidence_le_noncritical d x z (generalEligibleHeads d x) I₁ p.2.1)
  unfold GeneralPairPaymentContext.WeightedNumerical GeneralPairPaymentContext.sourceArm
    GeneralPairPaymentContext.targetArm backs matchingPairCreditIndicator
  rw [hlink]
  by_cases hm : 1 < edgeSum z ((d).backGroup p.2.1)
  all_goals
    simp only [edgeSum] at hm
    simp only [rowTarget,savingTerm,forceLoss,guardedMatchingTargetGain,positiveMatchingTargetGain,
      targetForceSlack,projectedOutgoingCoupon,basicOutgoingCoupon,sub_zero,edgeSum,hm,ite_true,ite_false] at h ⊢
    exact h

def GeneralPairPaymentContext.WeightedPair
    (p : (d).StarIndex × (d).StarIndex) : Prop :=
    currentSelectedHeadCost d x z K.C K.owner K.rootStar K.R (generalEligibleHeads d x)
        (generalRawCriticalHeads d x z K.a) K.a.head p.1+
      currentSelectedHeadCost d x z K.C K.owner K.rootStar K.R (generalEligibleHeads d x)
        (generalRawCriticalHeads d x z K.a) K.a.head p.2-
      24*retainedSelectedResidual d x z K.a.head p.2+
      24*extendedResidualIncomingDebt d x z K.a.head
        (K.a.internalUnmatchedHeads d (fixedGatePlan d x) x z K.C)
        (K.a.internalMatchingTargets d (fixedGatePlan d x) x z K.C) p.1 + (41/519+1/6670)*weight d x p.1.1 ≤
    refund d x z K.a (fixedCriticalHeads d x z (generalEligibleHeads d x))
        (generalRawCriticalHeads d x z K.a) p.1.1 + (4+0)*((((d).backGroup p.1.1).card : ℝ)+((d).backGroup p.2.1).card)+
      2*(flag d x₀ z p.1.1 + flag d x₀ z p.2.1)+
      (162/19)*(matchingPairCreditIndicator d K.a.head p : ℝ) +
      (if 0 < linkValue d x p.1.1 then shortfall ((d).backGroup p.1.1).card (1-x ((d).treeEdge p.1.1)-survivingExcess d x p.1.1) else 0)

theorem GeneralPairPaymentContext.weighted_pair (p : Cell d)
    (hp : p ∈ K.a.internalMatchingPairs d (fixedGatePlan d x) x z K.C) :
    K.WeightedPair G x₀ x z hs hc root p := by
  unfold GeneralPairPaymentContext.WeightedPair weight
  by_cases hpos : 0 < linkValue d x p.1.1
  · rw [ite_eq_left hpos,max_eq_left hpos.le]
    have h := K.weighted_numerical G x₀ x z hs hc root p hp hpos
    have harm := K.pair_arms G x₀ x z hs hc root p hp hpos
    have hd := (K.local_pair_data G x₀ x z hs hc root p hp).debt_cap.trans (min_le_left _ _)
    unfold GeneralPairPaymentContext.pairDebt at hd
    unfold GeneralPairPaymentContext.WeightedNumerical backs at h
    linarith only [harm,hd,h]
  have h := local_of_arithmetic all_general_pair_payments 0 le_rfl
    (arithmetic_of_small le_rfl (small_of_boxes boxes)) V E G x₀ x z hs hc root K p hp
  unfold GeneralPairPaymentContext.Augmented fee weight at h
  rw [ite_eq_right hpos,max_eq_right (not_lt.mp hpos)]
  rw [max_eq_right (not_lt.mp hpos)] at h
  linarith only [h]
/-- Bound the sum of all exceptional payments by the original positive block vector.
The incoming edge of a source is unique even when other parts of the cover overlap. -/
theorem GeneralPairPaymentContext.weighted_total :
    (∑ p ∈ K.a.internalMatchingPairs d (fixedGatePlan d x) x z K.C,
      if 0 < linkValue d x p.1.1 then shortfall ((d).backGroup p.1.1).card
        (1-x ((d).treeEdge p.1.1)-survivingExcess d x p.1.1) else 0) ≤
      (1/200:ℝ)*∑ e, max (1-20000*x₀ e) 0 := by
  let J := K.a.internalMatchingPairs d (fixedGatePlan d x) x z K.C
  let edge (p : Cell d) := if h : (d).tree.parent p.1.1 ≠ (d).tree.root then
      (d).treeEdge ⟨(d).tree.parent p.1.1,h⟩ else (d).treeEdge p.1.1
  have hn : 2 ≤ Fintype.card V := by have := K.hc.1; omega
  have hfixed (p : Cell d) (hp : p ∈ J) : p ∈ fixedMatchingStarPairs d x z K.C :=
    (mem_filter.mp hp).1
  have hlink (p : Cell d) (hp : p ∈ J) := mem_filter.mp (K.C.link_subset
    (mem_filter.mp (hfixed p hp)).2.1)
  have hsur (p : Cell d) (hp : p ∈ J) : SurvivingPositive d x p.1.1 := by
    have hl := (hlink p hp).2.2.1
    unfold survivingExcess at hl
    unfold SurvivingPositive
    linarith only [(lt_max_iff.mp hl).resolve_right (lt_irrefl _)]
  have hi : Set.InjOn edge (J : Set (Cell d)) := by
    intro p hp q hq he
    dsimp only [edge] at he
    rw [dite_eq_left (hlink p hp).2.1,dite_eq_left (hlink q hq).2.1] at he
    apply fixedMatchingStarPairs_fst_injective d x z K.C (hfixed p hp) (hfixed q hq)
    apply Subtype.ext
    exact surviving_centers_unique d hs K.hx hn _ _ (hsur p hp) (hsur q hq)
      (congrArg Subtype.val ((d).treeEdge_injective he))
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ (J.image edge))
    (f:=fun e => max (1-20000*x₀ e) 0) (fun _ _ _ => le_max_right _ _)
  rw [sum_image hi] at hsub
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsub (by norm_num : (0:ℝ) ≤ 1/200))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hnr := (hlink p hp).2.1
  have hin := surviving_incoming_complement d hs x K.hx p.1.1
    ⟨(d).tree.parent p.1.1,hnr⟩ rfl (hlink p hp).2.2.1
  have hdom := K.hdom (edge p)
  dsimp only [edge] at hdom ⊢
  rw [dite_eq_left hnr] at hdom ⊢
  unfold shortfall
  split_ifs
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply max_le _ (le_max_right _ _)
    rcases min_le_iff.mp (hdom.trans hin) with h|h
    · exact le_trans (by linarith only [h]) (le_max_left _ _)
    · exact le_trans (by linarith only [h]) (le_max_right _ _)
  all_goals positivity

end
end TSP.Improvements20261105

#print axioms TSP.Charged.weighted_arithmetic
#check TSP.Improvements20261105.GeneralPairPaymentContext.weighted_pair
#print axioms TSP.Improvements20261105.GeneralPairPaymentContext.weighted_pair

#check TSP.Improvements20261105.GeneralPairPaymentContext.weighted_total
#print axioms TSP.Improvements20261105.GeneralPairPaymentContext.weighted_total
