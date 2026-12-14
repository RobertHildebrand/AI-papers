import TSP.SignedEnvelope
import TSP.Improvements20261105.ScoredDFSBounds

namespace TSP.Charged
open Graph Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
section Search
variable [LinearOrder E] (G : Graph V E) (x : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (r : V)
local notation "d" => scoredDFS G x hs hc r

theorem winner_cap (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    (v : (d).tree.Child) (e) (he : e ∈ (d).group v) :
    x e ≤ x ((d).treeEdge v) + outgoingBackMass d x v := by
  have ho : 0 ≤ outgoingBackMass d x v := sum_nonneg fun e _ => hx.1 e
  by_cases hr : (d).tree.parent v = r
  · exact (scoredDFS_root_greedy G x hs hc r v hr e he).trans (le_add_of_nonneg_right ho)
  by_cases h : ScoredParameters.Gate ((d).backGroup v).card (starIncoming d x v) (starMaximum d x v)
  · have hle := scoredDFS_back_le_benchmark G x hs hc r hx.1 hb v ⟨hr,h⟩ e he
    refine hle.trans (ScoredParameters.benchmark_le_uncapped.trans ?_)
    exact add_le_add le_rfl (mul_le_of_le_one_left ho (ScoredParameters.coefficient_bounds _).2.le)
  exact (scoredDFS_unscored_greedy G x hs hc r v h e he).trans (le_add_of_nonneg_right ho)
end Search

variable [DecidableEq E] {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

def Winner (x : E → ℝ) : Prop :=
  ∀ v : d.tree.Child, ∀ e ∈ d.group v, x e ≤ x (d.treeEdge v) + outgoingBackMass d x v

noncomputable def backs (v : d.tree.Child) : ℝ := (d.backGroup v).card

theorem link_geometry (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    (hw : Winner d x) (v : d.tree.Child) (hv : v ∈ projectionLinks d x) :
    (backs d v + 1) * (survivingExcess d x v - outgoingBackMass d x v) ≤ backs d v - 1 := by
  let t := backs d v
  let o := outgoingBackMass d x v
  let q := x (d.treeEdge v)
  let a := survivingExcess d x v
  have ho : 0 ≤ o := sum_nonneg fun e _ => hx.1 e
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have ha : a ≤ 1 - q := (survivingExcess_bounds d hs hx hb v).2
  have hp : 0 < a := (mem_filter.mp hv).2.2.1
  have hz : a = edgeSum x (d.backGroup v) - 1 - degreeExcess G x (d.tree.parent v) :=
    max_eq_left ((lt_max_iff.mp hp).resolve_right (lt_irrefl _)).le
  have hη : 0 ≤ degreeExcess G x (d.tree.parent v) := by
    apply sub_nonneg.mpr
    exact hx.2 _ (singleton_nonempty _) ⟨d.tree.root,mem_compl.mpr (by
      simpa [eq_comm] using (mem_filter.mp hv).2.1)⟩
  have hmass := sum_le_sum (s:=d.backGroup v) fun e he => hw v e (mem_sdiff.mp he).1
  rw [sum_const,nsmul_eq_mul] at hmass
  change edgeSum x (d.backGroup v) ≤ t * (q + o) at hmass
  change (t+1)*(a-o) ≤ t-1
  linarith only [hz,hη,hmass,ho,mul_le_mul_of_nonneg_left ha ht]

theorem positive_needs_six (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    (hw : Winner d x) (v : d.tree.Child) (hv : v ∈ projectionLinks d x)
    (hp : 0 < linkValue d x v) : 6 ≤ (d.backGroup v).card := by
  have h := link_geometry d hs hx hb hw v hv
  unfold linkValue priceP priceQ at hp
  have hn : 0 ≤ backs d v := Nat.cast_nonneg _
  by_contra! hlt
  have h5 : backs d v ≤ 5 := by unfold backs; exact_mod_cast (show (d.backGroup v).card ≤ 5 by omega)
  linarith only [h,h5,mul_pos (show 0 < backs d v + 1 by linarith) hp]

theorem link_price (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    (hw : Winner d x) (v : d.tree.Child) (hv : v ∈ projectionLinks d x) :
    weight d x v ≤ (1927/720)*(backs d v+1) := by
  have h := link_geometry d hs hx hb hw v hv
  have ht : 0 ≤ backs d v := Nat.cast_nonneg _
  have hq : 0 ≤ 1927*(backs d v+1)^2 - 48024*(backs d v+1) + 298800 := by
    by_cases hl : (d.backGroup v).card ≤ 11
    · have h11 : backs d v ≤ 11 := by unfold backs; exact_mod_cast hl
      nlinarith [sq_nonneg (11-backs d v)]
    · have h12 : 12 ≤ backs d v := by unfold backs; exact_mod_cast (show 12 ≤ (d.backGroup v).card by omega)
      nlinarith [sq_nonneg (backs d v-12)]
  unfold weight linkValue priceP priceQ
  apply max_le _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < backs d v + 1 by positivity)
  linarith only [h,hq]

theorem matching_inj (C : Cover d x z) :
    Set.InjOn (unaryNext d) (C.matching : Set d.tree.Child) ∧
    Disjoint C.matching (C.matching.image (unaryNext d)) := by
  have hloop (i) (hi : i ∈ C.matching) : id i ≠ unaryNext d i := by
    intro h
    have hd := d.tree.parent_depth (unaryNext d i) (unaryNext d i).2
    change i = unaryNext d i at h
    rw [projectionLinks_parent d x i (C.link_subset hi),← h] at hd
    omega
  have hh := (matching_endpoint_disjointness id _ _ hloop C.matching_endpoints).2
  simpa using hh

theorem receiver_back (hs : G.IsSimple) (hb : ∀ e, x e ≤ 1)
    (Z : Projection d x₀ x z) (C : Cover d x z) (i) (hi : i ∈ C.matching) :
    1 ≤ backs d (unaryNext d i) := by
  have hi' := C.link_subset hi
  have he := projectionLinks_receiver_identity d hs x z Z.mass i hi'
  have ht := (mem_filter.mp hi').2.2.2.2
  have hpos : 0 < edgeSum z (d.backGroup (unaryNext d i)) := by
    linarith [hb (d.treeEdge (unaryNext d i))]
  have hn : (d.backGroup (unaryNext d i)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,edgeSum,sum_empty] at hpos
    exact lt_irrefl _ hpos
  unfold backs
  exact_mod_cast (show 1 ≤ (d.backGroup (unaryNext d i)).card from card_pos.mpr hn)

theorem matched_backs (C : Cover d x z) (J : Finset d.tree.Child) (hJ : J ⊆ C.matching) :
    (∑ i ∈ J, (backs d i + backs d (unaryNext d i))) ≤ (d.backEdges.card:ℝ) := by
  have hi : Set.InjOn (unaryNext d) (J : Set d.tree.Child) := fun _ h _ h2 he => (matching_inj d C).1 (hJ h) (hJ h2) he
  have hd : Disjoint J (J.image (unaryNext d)) :=
    Disjoint.mono hJ (image_mono _ hJ) (matching_inj d C).2
  rw [sum_add_distrib, ← sum_image (f:=backs d) hi, ← sum_union hd]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => show 0 ≤ backs d i from Nat.cast_nonneg _)).trans ?_
  have h := sum_backGroup_mass d (fun _ => (1:ℝ))
  simp only [edgeSum,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.le

theorem matched_upper (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    (hw : Winner d x) (Z : Projection d x₀ x z) (C : Cover d x z) :
    totalH d C ≤ (1927/720)*(d.backEdges.card:ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (matched_backs d C C.matching (Subset.refl _)) (by norm_num : (0:ℝ) ≤ 1927/720))
  rw [mul_sum]
  exact sum_le_sum fun i hi => (link_price d hs hx hb hw i (C.link_subset hi)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (receiver_back d hs hb Z C i hi)) (by norm_num))
#print axioms matched_upper
end TSP.Charged
