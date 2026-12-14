import TSP.Improvements20261105.GlobalRefinedIncidence

/- Modified versions of the GST incidence lemmas. The critical membership
   and the raw set are kept fixed throughout. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3200000
namespace TSP.Improvements20261105
open Graph Chapter05 Chapter06 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable {G : Graph V E} (d : DFSData G)

noncomputable def sharp_clippedCriticalIncidence (x z : E → ℝ) (s : d.tree.Child) : ℝ :=
  max (rawCriticalIncidence d x z s) (-(20720 / 519) * (2 - edgeSum z (d.backGroup s)))

theorem sharp_canonical_singleton_clipped_payment (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (P : GatePlan d) (hP : P.RespectsTree d) (t : d.tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (r : FlowVertex d) (s : d.tree.Child) (hheads : a.componentHeads d P r = {s})
    (x z : E → ℝ) (hx : ∀ e, 0 ≤ x e) (hzx : ∀ e, z e ≤ x e) :
    0 ≤ sharp_clippedCriticalIncidence d x z s + 48 * (edgeSum x (d.backGroup s) - edgeSum z (d.backGroup s)) +
      (20720 / 519) * a.outgoingDeficit d P (fun b => x b.1) r := by
  have hshort := canonical_singleton_parent_mass_shortfall d hs hc P hP t ht f hf hb a ha hcan
    r s hheads (fun b => x b.1) (fun b => z b.1) (fun b => hx b.1)
  simp only [ownBackMass_original] at hshort
  have hfloor : -(20720 / 519 : ℝ) * (2 - edgeSum z (d.backGroup s)) ≤ sharp_clippedCriticalIncidence d x z s :=
    le_max_right _ _
  have hrem : edgeSum z (d.backGroup s) ≤ edgeSum x (d.backGroup s) :=
    Finset.sum_le_sum (fun e _ => hzx e)
  linarith

noncomputable def sharp_fixedIncidenceCharge (x z : E → ℝ) (C : Finset d.tree.Child)
    (s : d.tree.Child) : ℝ :=
  if s ∈ C then sharp_clippedCriticalIncidence d x z s else noncriticalIncidence d z s

theorem sharp_fixedIncidenceCharge_sum (x z : E → ℝ) (H C : Finset d.tree.Child) :
    (∑ s ∈ H, sharp_fixedIncidenceCharge d x z C s) =
      (∑ s ∈ H ∩ C, sharp_clippedCriticalIncidence d x z s) +
      ∑ s ∈ H \ (H ∩ C), noncriticalIncidence d z s := by
  rw [← Finset.sum_sdiff (f := sharp_fixedIncidenceCharge d x z C) Finset.inter_subset_left]
  have hi : (∑ s ∈ H ∩ C, sharp_fixedIncidenceCharge d x z C s) =
      ∑ s ∈ H ∩ C, sharp_clippedCriticalIncidence d x z s := by
    apply Finset.sum_congr rfl
    intro s hs
    simp only [sharp_fixedIncidenceCharge, if_pos (Finset.mem_inter.mp hs).2]
  have ho : (∑ s ∈ H \ (H ∩ C), sharp_fixedIncidenceCharge d x z C s) =
      ∑ s ∈ H \ (H ∩ C), noncriticalIncidence d z s := by
    apply Finset.sum_congr rfl
    intro s hs
    have hm := Finset.mem_sdiff.mp hs
    have hn : s ∉ C := fun hc => hm.2 (Finset.mem_inter.mpr ⟨hm.1, hc⟩)
    simp only [sharp_fixedIncidenceCharge, if_neg hn]
  rw [hi, ho, add_comm]

theorem sharp_fixedIncidenceCharge_sum_noncritical (x z : E → ℝ) (H C : Finset d.tree.Child)
    (hC : ¬(H ∩ C).Nonempty) :
    (∑ s ∈ H, sharp_fixedIncidenceCharge d x z C s) = ∑ s ∈ H, noncriticalIncidence d z s := by
  rw [sharp_fixedIncidenceCharge_sum, Finset.not_nonempty_iff_eq_empty.mp hC]
  simp

noncomputable def sharp_refinedIncidenceCharge (x z : E → ℝ) (C R : Finset d.tree.Child)
    (s : d.tree.Child) : ℝ :=
  if s ∈ C then (if s ∈ R then rawCriticalIncidence d x z s else sharp_clippedCriticalIncidence d x z s)
  else noncriticalIncidence d z s

theorem sharp_refinedIncidenceCharge_critical (x z : E → ℝ) (C R : Finset d.tree.Child)
    (s : d.tree.Child) (hs : s ∈ C) : rawCriticalIncidence d x z s ≤ sharp_refinedIncidenceCharge d x z C R s := by
  unfold sharp_refinedIncidenceCharge
  rw [if_pos hs]
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem sharp_refinedIncidenceCharge_noncritical (x z : E → ℝ) (C R : Finset d.tree.Child)
    (s : d.tree.Child) (hs : s ∉ C) : sharp_refinedIncidenceCharge d x z C R s = noncriticalIncidence d z s := by
  simp [sharp_refinedIncidenceCharge, hs]

theorem sharp_refinedIncidenceCharge_outside (x z : E → ℝ) (C R : Finset d.tree.Child)
    (s : d.tree.Child) (hs : s ∉ R) : sharp_refinedIncidenceCharge d x z C R s = sharp_fixedIncidenceCharge d x z C s := by
  simp [sharp_refinedIncidenceCharge, sharp_fixedIncidenceCharge, hs]

theorem sharp_raw_mixed_sum_le_refined (x z : E → ℝ) (H C R : Finset d.tree.Child) :
    (∑ s ∈ H ∩ C, rawCriticalIncidence d x z s) +
      (∑ s ∈ H \ (H ∩ C), mixedNoncriticalIncidence d z s) ≤
      ∑ s ∈ H, sharp_refinedIncidenceCharge d x z C R s := by
  rw [← Finset.sum_sdiff (f := sharp_refinedIncidenceCharge d x z C R) Finset.inter_subset_left]
  conv_rhs => rw [add_comm]
  apply add_le_add
  · exact Finset.sum_le_sum (fun s hs => sharp_refinedIncidenceCharge_critical d x z C R s (Finset.mem_inter.mp hs).2)
  · apply Finset.sum_le_sum
    intro s hs
    have hh := Finset.mem_sdiff.mp hs
    have hn : s ∉ C := fun hc => hh.2 (Finset.mem_inter.mpr ⟨hh.1, hc⟩)
    rw [sharp_refinedIncidenceCharge_noncritical d x z C R s hn]
    exact le_max_right _ _

theorem sharp_canonical_uniform_parent_incidence (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (x₀ : E → ℝ) (hx₀ : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpositive : ∀ e, 0 < x₀ e)
    (P : GatePlan d) (hP : P.RespectsTree d) (t : d.tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (r : a.Component d P) (hr : r ∈ a.internalComponents d P)
    (x z : E → ℝ) (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hz : ∀ e, 0 ≤ z e) (hzx : ∀ e, z e ≤ x e)
    (C : Finset d.tree.Child) (hscore : ScoreComparisons d x C)
    (q : d.tree.Child → ℝ) (hq : ∀ s ∈ a.componentHeads d P r, 0 ≤ q s)
    (hpack : ∀ s ∈ a.componentHeads d P r, edgeSum z (d.backGroup s) ≤ 2 - q s)
    (hsmall : ∀ s ∈ a.componentHeads d P r, (d.backGroup s).card ≤ 3 →
      ∀ e ∈ d.backGroup s, z e ≤ q s) :
    24 * (1 + ((a.componentEmptyChildren d hs hc P r).card : ℝ) - (a.componentHeads d P r).card) ≤
      (∑ s ∈ a.componentHeads d P r, sharp_fixedIncidenceCharge d x z C s) -
      (162 / 19) * (G.internalEdges (headCenters d
        (retainedIncidenceHeads d z (a.componentHeads d P r) C))).card +
      48 * (∑ s ∈ a.componentHeads d P r, ownProjectionLoss d x z s) +
      (20720 / 519) * a.outgoingDeficit d P (fun b => x b.1) r := by
  have hdef := a.outgoingDeficit_nonneg d P (fun b => x b.1) r
  by_cases hC : ((a.componentHeads d P r) ∩ C).Nonempty
  · by_cases hnonex : 0 < (a.componentEmptyChildren d hs hc P r).card ∨
        2 ≤ (a.componentHeads d P r).card
    · have hi := canonical_critical_parent_bound d hs hc x₀ hx₀ hpositive P hP t ht f hf hb a ha hcan
        r ((a.componentHeads d P r) ∩ C) Finset.inter_subset_left hC hnonex
        x z hx hcap hz hzx (hscore.restrict d Finset.inter_subset_right) q hq hpack hsmall
      have hsum :
          (∑ s ∈ (a.componentHeads d P r) ∩ C, rawCriticalIncidence d x z s) +
          (∑ s ∈ a.componentHeads d P r \ ((a.componentHeads d P r) ∩ C), mixedNoncriticalIncidence d z s) ≤
          ∑ s ∈ a.componentHeads d P r, sharp_fixedIncidenceCharge d x z C s := by
        rw [sharp_fixedIncidenceCharge_sum]
        exact add_le_add (Finset.sum_le_sum (fun s _ => le_max_left _ _))
          (Finset.sum_le_sum (fun s _ => le_max_right _ _))
      have hloss := leafProjectionLoss_le_heads d x z hzx _ _ (a.chosenLeaves_heads_in d hs hc ha r)
      simp only [retainedIncidenceHeads, if_pos hC]
      linarith
    · have hhpos := Finset.card_pos.mpr (hC.mono Finset.inter_subset_left)
      have hH : (a.componentHeads d P r).card = 1 := by omega
      have hK : (a.componentEmptyChildren d hs hc P r).card = 0 := by omega
      obtain ⟨s, hHs⟩ := Finset.card_eq_one.mp hH
      have hsC : s ∈ C := by
        obtain ⟨u, hu⟩ := hC
        have hh := Finset.mem_inter.mp hu
        rw [hHs, Finset.mem_singleton] at hh
        exact hh.1 ▸ hh.2
      have hpay := sharp_canonical_singleton_clipped_payment d hs hc P hP t ht f hf hb a ha hcan
        r s hHs x z hx.1 hzx
      rw [hHs, hK, retainedIncidenceHeads_singleton d z s C hsC,
        singleton_center_edges_zero d hs s, Finset.sum_singleton, Finset.sum_singleton]
      simp only [sharp_fixedIncidenceCharge, if_pos hsC, ownProjectionLoss] at *
      norm_num at *
      exact hpay
  · have hi := canonical_old_parent_incidence d hs hc x₀ hx₀ hpositive P hP t ht f hf hb a ha hcan
      r hr x z hx hcap hz hzx q hq hpack hsmall
    have hsum : 24 * (∑ s ∈ a.componentHeads d P r, oldIncidence d z s) ≤
        ∑ s ∈ a.componentHeads d P r, sharp_fixedIncidenceCharge d x z C s := by
      rw [sharp_fixedIncidenceCharge_sum_noncritical d x z _ C hC, Finset.mul_sum]
      exact Finset.sum_le_sum (fun s _ => le_max_left _ _)
    have he : (0 : ℝ) ≤ (G.internalEdges (headCenters d
        (a.componentHeads d P r \ countExcluded d (1 / 2) z (a.componentHeads d P r) ∅))).card :=
      Nat.cast_nonneg _
    simp only [retainedIncidenceHeads, if_neg hC]
    linarith

theorem sharp_canonical_refined_parent_incidence (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (x₀ : E → ℝ) (hx₀ : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpositive : ∀ e, 0 < x₀ e)
    (P : GatePlan d) (hP : P.RespectsTree d) (t : d.tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (r : a.Component d P) (hr : r ∈ a.internalComponents d P)
    (x z : E → ℝ) (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hz : ∀ e, 0 ≤ z e) (hzx : ∀ e, z e ≤ x e)
    (C : Finset d.tree.Child) (hscore : ScoreComparisons d x C)
    (R : Finset d.tree.Child) (hRC : R ⊆ C)
    (hR : ∀ s ∈ R, 2 ≤ (a.componentHeads d P (a.headComponent d P s)).card)
    (q : d.tree.Child → ℝ) (hq : ∀ s ∈ a.componentHeads d P r, 0 ≤ q s)
    (hpack : ∀ s ∈ a.componentHeads d P r, edgeSum z (d.backGroup s) ≤ 2 - q s)
    (hsmall : ∀ s ∈ a.componentHeads d P r, (d.backGroup s).card ≤ 3 →
      ∀ e ∈ d.backGroup s, z e ≤ q s) :
    24 * (1 + ((a.componentEmptyChildren d hs hc P r).card : ℝ) - (a.componentHeads d P r).card) ≤
      (∑ s ∈ a.componentHeads d P r, sharp_refinedIncidenceCharge d x z C R s) -
      (162 / 19) * (G.internalEdges (headCenters d
        (retainedIncidenceHeads d z (a.componentHeads d P r) C))).card +
      48 * (∑ s ∈ a.componentHeads d P r, ownProjectionLoss d x z s) +
      (20720 / 519) * a.outgoingDeficit d P (fun b => x b.1) r := by
  by_cases hhit : (a.componentHeads d P r ∩ R).Nonempty
  · obtain ⟨s, hsPair⟩ := hhit
    have hsH := (Finset.mem_inter.mp hsPair).1
    have hsR := (Finset.mem_inter.mp hsPair).2
    have hcard := hR s hsR
    rw [a.headComponent_eq_of_mem d P r s hsH] at hcard
    have hC : (a.componentHeads d P r ∩ C).Nonempty :=
      ⟨s, Finset.mem_inter.mpr ⟨hsH, hRC hsR⟩⟩
    have hi := canonical_critical_parent_bound d hs hc x₀ hx₀ hpositive P hP t ht f hf hb a ha hcan
      r (a.componentHeads d P r ∩ C) Finset.inter_subset_left hC (Or.inr hcard)
      x z hx hcap hz hzx (hscore.restrict d Finset.inter_subset_right) q hq hpack hsmall
    have hsum := sharp_raw_mixed_sum_le_refined d x z (a.componentHeads d P r) C R
    have hloss := leafProjectionLoss_le_heads d x z hzx _ _ (a.chosenLeaves_heads_in d hs hc ha r)
    have hdef := a.outgoingDeficit_nonneg d P (fun b => x b.1) r
    simp only [retainedIncidenceHeads, if_pos hC]
    linarith
  · have he : (∑ s ∈ a.componentHeads d P r, sharp_refinedIncidenceCharge d x z C R s) =
        ∑ s ∈ a.componentHeads d P r, sharp_fixedIncidenceCharge d x z C s := by
      apply Finset.sum_congr rfl
      intro s hs
      exact sharp_refinedIncidenceCharge_outside d x z C R s
        (fun hr => hhit ⟨s, Finset.mem_inter.mpr ⟨hs, hr⟩⟩)
    rw [he]
    exact sharp_canonical_uniform_parent_incidence d hs hc x₀ hx₀ hpositive P hP t ht f hf hb a ha hcan
      r hr x z hx hcap hz hzx C hscore q hq hpack hsmall

theorem sharp_canonical_global_refined_incidence (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (x₀ : E → ℝ) (hx₀ : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpositive : ∀ e, 0 < x₀ e)
    (P : GatePlan d) (hP : P.RespectsTree d) (t : d.tree.Child → ℝ) (ht : ∀ v, 0 ≤ t v)
    (f : GatedArc d → ℝ) (hf : Chapter06.Balanced (gatedNetwork d P) f)
    (hb : RealFlowBounds (gatedLower d P) (gatedAugmentedUpper d P t) f)
    (a : GatedDrops d) (ha : a.Admissible d P) (hcan : CanonicalGatedFor d P t f (a.potential d P))
    (x z : E → ℝ) (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hz : ∀ e, 0 ≤ z e) (hzx : ∀ e, z e ≤ x e)
    (C : Finset d.tree.Child) (hscore : ScoreComparisons d x C)
    (R : Finset d.tree.Child) (hRC : R ⊆ C)
    (hR : ∀ s ∈ R, 2 ≤ (a.componentHeads d P (a.headComponent d P s)).card)
    (q : d.tree.Child → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hpack : ∀ s, edgeSum z (d.backGroup s) ≤ 2 - q s)
    (hsmall : ∀ s, (d.backGroup s).card ≤ 3 → ∀ e ∈ d.backGroup s, z e ≤ q s) :
    24 * a.value d P (fun _ => 0) ≤
      (∑ s ∈ a.selectedHeads d, sharp_refinedIncidenceCharge d x z C R s) +
      24 * ((a.headfulLeafComponents d P).card - 1 - (a.selectedRootHeads d).card -
        ∑ s : d.tree.Child, (a.penalty d P s : ℝ)) -
      (162 / 19) * (∑ r ∈ a.internalComponents d P, (a.incidenceEdgeCount d P z C r : ℝ)) +
      48 * (∑ s ∈ a.selectedHeads d, ownProjectionLoss d x z s) +
      (20720 / 519) * (edgeSum x Finset.univ - Fintype.card V) := by
  let err (r : a.Component d P) : ℝ :=
    -(162 / 19) * a.incidenceEdgeCount d P z C r +
      48 * (∑ s ∈ a.componentHeads d P r, ownProjectionLoss d x z s) +
      (20720 / 519) * a.outgoingDeficit d P (fun b => x b.1) r
  have hi := canonical_dual_incidence_sum d hs hc P hP t ht f hf hb a ha hcan
    24 (sharp_refinedIncidenceCharge d x z C R) err (by
      intro r hr
      have h := sharp_canonical_refined_parent_incidence d hs hc x₀ hx₀ hpositive P hP t ht f hf hb a ha hcan
        r hr x z hx hcap hz hzx C hscore R hRC hR q (fun s _ => hq s) (fun s _ => hpack s) (fun s _ => hsmall s)
      dsimp [err, GatedDrops.incidenceEdgeCount]
      linarith)
  have he : (∑ r ∈ a.internalComponents d P, err r) =
      -(162 / 19) * (∑ r ∈ a.internalComponents d P, (a.incidenceEdgeCount d P z C r : ℝ)) +
      48 * (∑ s ∈ a.selectedHeads d, ownProjectionLoss d x z s) +
      (20720 / 519) * (∑ r ∈ a.internalComponents d P, a.outgoingDeficit d P (fun b => x b.1) r) := by
    dsimp [err]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [canonical_internal_head_charge_sum d hs hc P hP t ht f hf hb a ha hcan]
  rw [he] at hi
  have hdef := a.outgoingDeficit_subset_bound d hs hc P hx hcap (a.internalComponents d P)
  linarith


theorem sharp_discount (x z : E → ℝ) (C R : Finset d.tree.Child) (s : d.tree.Child)
    (h : edgeSum z (d.backGroup s) ≤ 2) :
    sharp_refinedIncidenceCharge d x z C R s ≤ refinedIncidenceCharge d x z C R s := by
  unfold sharp_refinedIncidenceCharge refinedIncidenceCharge
  split_ifs
  all_goals first | exact le_rfl | exact max_le_max le_rfl (by linarith)

#print axioms sharp_canonical_global_refined_incidence
end TSP.Improvements20261105
