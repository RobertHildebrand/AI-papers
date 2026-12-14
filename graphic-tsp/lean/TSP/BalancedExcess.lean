import TSP.RootCosts
import TSP.Endpoint
/- Balanced weights -/
set_option maxHeartbeats 1400000
namespace TSP.Balanced
open TSP.Charged (Projection Winner backs link_geometry winner_cap excess)
open Graph Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Manuscript20261020 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G)

noncomputable abbrev priceP : ℝ := 90
noncomputable abbrev priceQ : ℝ := 52
abbrev Cover (x z : E → ℝ) := ProjectedCoverWitness d x z priceP priceQ

open TSP.Charged (Projection Winner backs link_geometry winner_cap excess)
theorem project_and_match (hs : G.IsSimple) {x₀ x : E → ℝ} (hx : G.SubtourFeasible x)
    (hcap : ∀ e, x e ≤ 1) (hdom : ∀ e, min (x₀ e) 1 ≤ x e) (hn : 2 ≤ Fintype.card V)
    (priority : ∀ (v : d.tree.Child) e, e ∈ d.group v → x e = 1 → x (d.treeEdge v) = 1) :
    ∃ z, Projection d x₀ x z ∧ Nonempty (Cover d x z) := by
  obtain ⟨z,hz,htr,hm,hb,hp⟩ := exists_fixed_projection d hs hx hcap hdom hn priority
    (allFullOverrideTargets d x) (allFullOverrideTargets_valid d x)
  exact ⟨z,⟨hz,htr,hm,hb,hp⟩,exists_fixed_projected_cover d hs x z hx hn hcap hm
    priceP priceQ (by unfold priceP; norm_num) (by unfold priceQ; norm_num)
    (by unfold priceP priceQ; norm_num)⟩

noncomputable def linkValue (x : E → ℝ) (v : d.tree.Child) : ℝ :=
  priceP * survivingExcess d x v - priceQ - priceP * outgoingBackMass d x v

noncomputable def weight (x : E → ℝ) (v : d.tree.Child) := max (linkValue d x v) 0

variable {x₀ x z : E → ℝ}
noncomputable def totalH (C : Cover d x z) := ∑ v ∈ C.matching, weight d x v
noncomputable def rebateH (C : Cover d x z) :=
  (∑ v ∈ C.matching, max (-(linkValue d x v)) 0) -
  ∑ v ∈ univ \ matchingEndpoints id (unaryNext d) C.matching, fixedCoverFloor d x z priceQ v

theorem signed_identity (C : Cover d x z) :
    (∑ v, C.cover v) + rebateH d C = totalH d C := by
  rw [C.total_cost, rebateH, totalH]
  have he : (∑ v ∈ C.matching, linkValue d x v) + (∑ v ∈ C.matching, max (-(linkValue d x v)) 0)
      = ∑ v ∈ C.matching, weight d x v := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold weight
    rcases le_total 0 (linkValue d x i) with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),add_neg_cancel]
  unfold linkValue at he ⊢
  linarith only [he]

theorem rebate_nonneg (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hc : ∀ e, x e ≤ 1)
    (C : Cover d x z) : 0 ≤ rebateH d C :=
  sub_nonneg.mpr (le_trans (sum_nonpos fun v _ =>
    fixedCoverFloor_nonpositive d hs x z hx hc priceQ (by unfold priceQ; norm_num) v)
    (sum_nonneg fun _ _ => le_max_right _ _))

noncomputable def inc (C : Cover d x z) := coveredPIncrease d x priceP priceQ C.cover

noncomputable def deficit (C : Cover d x z) (i : d.tree.Child) :=
  priceP * (edgeSum x (d.backGroup i) - 1 - inc d C i) -
    priceQ * (x (d.treeEdge i) + preliminaryQIncrease d x i)

noncomputable def usual (x z : E → ℝ) (i : d.tree.Child) :=
  priceP * tau (edgeSum x (d.group i)) (degreeExcess G x (d.tree.parent i)) +
    fixedCoverFloor d x z priceQ i

noncomputable def receive (C : Cover d x z) (s : d.tree.Child) :=
  priceP * (inc d C s - outgoingBackMass d x s) -
    priceQ * (1 - x (d.treeEdge s) - outgoingBackMass d x s)

/-- Explicit upper envelope for the two normalized arms. Groups without
    back edges have no contribution after the ordinary baseline. -/
noncomputable def envelope (C : Cover d x z) (i : d.tree.Child) : ℝ :=
  if (d.backGroup i).Nonempty then
    max (deficit d C i)
      (if h : d.tree.parent i ≠ d.tree.root then
        let s : d.tree.Child := ⟨d.tree.parent i,h⟩
        if s ∈ projectionLinks d x then max (usual d x z i) (receive d C s)
        else usual d x z i
       else priceP)
  else 0

theorem envelope_local (hs : G.IsSimple) (hx : G.SubtourFeasible x)
    (hn : 2 ≤ Fintype.card V) (hc : ∀ e, x e ≤ 1) (Z : Projection d x₀ x z)
    (C : Cover d x z) (i : d.tree.Child) :
    envelope d C i ≤ C.cover i + priceP * fixedProjectionCharge d x (allFullOverrideTargets d x) i +
      (if d.tree.parent i = d.tree.root then priceP else 0) := by
  have hP : 0 < priceP := by unfold priceP; norm_num
  have hQ : 0 ≤ priceQ := by unfold priceQ; norm_num
  have hr := C.floor_bound i
  let b := fixedProjectionCharge d x (allFullOverrideTargets d x) i
  have hb : 0 ≤ priceP * b := mul_nonneg hP.le ((tau_nonneg _ _).trans (le_max_left _ _))
  have hm : priceP * fixedRemoval d x (allFullOverrideTargets d x) i ≤ priceP * b :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hP.le
  have hf : usual d x z i ≤ C.cover i + priceP*b :=
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hP.le) hr).trans_eq (add_comm _ _)
  change envelope d C i ≤ C.cover i + priceP*b + _
  rw [envelope]
  split
  · apply max_le
    · by_cases h : d.tree.parent i = d.tree.root
      · rw [if_pos h]
        rw [fixedCoverFloor,if_pos h] at hr
        have he := fixed_projected_excess_eq d hs x z hx hn _ Z.mass i
        have ht := (le_max_left _ _).trans_eq he
        have hu := (survivingExcess_bounds d hs hx hc i).2
        have h1 : edgeSum z (d.backGroup i) - 1 ≤ 1 := by linarith [hx.1 (d.treeEdge i)]
        rw [Z.mass] at h1
        have hi : 0 ≤ inc d C i := (coveredPIncrease_bounds d hs x z hx hn hc Z.mass priceP priceQ hP hQ C i).1
        have hh := (preliminaryQIncrease_bounds d hs hx hc i).1
        unfold deficit
        linarith only [mul_le_mul_of_nonneg_left h1 hP.le,hm,hr,mul_nonneg hP.le hi,
          mul_nonneg hQ (add_nonneg (hx.1 (d.treeEdge i)) hh)]
      · rw [if_neg h,add_zero]
        have ht := coveredPIncrease_deficit d hs x z hx hn hc Z.mass priceP priceQ hP hQ C i h
        rw [Z.mass] at ht
        unfold deficit inc
        linarith only [ht,hm]
    · by_cases h : d.tree.parent i = d.tree.root
      · rw [dif_neg (not_not.mpr h), if_pos h]
        rw [fixedCoverFloor,if_pos h] at hr
        linarith only [hr,hb]
      · rw [dif_pos h,if_neg h,add_zero]
        let s : d.tree.Child := ⟨d.tree.parent i,h⟩
        by_cases hl : s ∈ projectionLinks d x
        · rw [if_pos hl]
          refine max_le hf ?_
          have he : unaryNext d s = i :=
            ((unaryNext_spec d s (mem_filter.mp hl).2.2.2.1).2 i rfl).symm
          have ht := (coveredPIncrease_link d hs x z hx hn hc Z.mass priceP priceQ hP hQ C s hl).2.2.2
          rw [he] at ht
          exact ht.trans (le_add_of_nonneg_right hb)
        · rw [if_neg hl]; exact hf
  next he =>
    have hz : edgeSum z (d.backGroup i) = 0 := by rw [not_nonempty_iff_eq_empty.mp he,edgeSum,sum_empty]
    have he' := fixedCoverFloor_baseline_lower d hs x z hx hn hc Z.mass priceQ hQ i
    rw [hz,add_zero,max_eq_right (sub_nonpos.mpr (hc _)),mul_zero] at he'
    exact add_nonneg (add_nonneg (he'.trans hr) hb) (by split <;> first | exact hP.le | exact le_rfl)

theorem envelope_sum (hs : G.IsSimple) (ht : IsTwoVertexConnected G) (hx : G.SubtourFeasible x)
    (hc : ∀ e, x e ≤ 1) (Z : Projection d x₀ x z) (C : Cover d x z) :
    (∑ i, envelope d C i) + rebateH d C ≤
      priceP + 2*priceP*(edgeSum x univ - (Fintype.card V:ℝ)) + totalH d C := by
  have hn : 2 ≤ Fintype.card V := by have hh := ht.1; omega
  have h := sum_le_sum (s:=univ) fun i _ => envelope_local d hs hx hn hc Z C i
  have hroot : (∑ i : d.tree.Child, if d.tree.parent i = d.tree.root then priceP else 0) ≤ priceP := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hcard : (univ.filter fun i : d.tree.Child => d.tree.parent i = d.tree.root).card ≤ 1 :=
      card_le_one.mpr fun i hi j hj => root_children_unique d ht i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact mul_le_of_le_one_left (by unfold priceP; norm_num) (by exact_mod_cast hcard)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h
  have hb := fixedProjection_total_budget d hs hx hn _ (allFullOverrideTargets_valid d x)
  linarith only [h,hroot,signed_identity d C,mul_le_mul_of_nonneg_left hb (by unfold priceP; norm_num : 0 ≤ priceP)]
#print axioms project_and_match
#print axioms envelope_sum
def RawTwo (C : Cover d x z) : Prop :=
  (187)*(G.tsp:ℝ) ≤ (187+priceP/2)*((Fintype.card V:ℝ)-1) +
    priceQ/2*G.subtourLP + ∑ i, envelope d C i

theorem two_estimate (hs : G.IsSimple) (hc : IsTwoVertexConnected G) (hx : G.SubtourFeasible x)
    (hb : ∀ e, x e ≤ 1) (ho : edgeSum x univ = G.subtourLP)
    (Z : Projection d x₀ x z) (C : Cover d x z) (h : RawTwo d C) :
    187*(G.tsp:ℝ) ≤ 258*G.subtourLP-52*excess G-142+1*(totalH d C-rebateH d C) := by
  have he := envelope_sum d hs hc hx hb Z C
  rw [ho] at he
  unfold RawTwo priceP priceQ at h
  unfold priceP at he
  unfold TSP.Charged.excess
  linarith only [he,h]

end TSP.Balanced

namespace TSP.Balanced
open TSP.Charged (Projection Winner backs link_geometry winner_cap excess)
open Graph Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable [DecidableEq E] {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

theorem link_price (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    (hw : Winner d x) (v : d.tree.Child) (hv : v ∈ projectionLinks d x) :
    weight d x v ≤ (2)*(backs d v+1) := by
  have h := link_geometry d hs hx hb hw v hv
  have ht : 0 ≤ backs d v := Nat.cast_nonneg _
  have hq : 0 ≤ 2*(backs d v+1)^2 - 38*(backs d v+1) + 180 := by
    by_cases hl : (d.backGroup v).card ≤ 8
    · have h1 : backs d v ≤ 8 := by unfold backs; exact_mod_cast hl
      nlinarith [sq_nonneg (8-backs d v)]
    · have h2 : 9 ≤ backs d v := by unfold backs; exact_mod_cast (show 9 ≤ (d.backGroup v).card by omega)
      nlinarith [sq_nonneg (backs d v-9)]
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

end TSP.Balanced
namespace TSP.Balanced
open TSP.Charged (Projection Winner backs link_geometry winner_cap excess)
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x z : E → ℝ}

noncomputable def blend {I : Type} (A Y : I → ℝ) (i : I) : ℝ :=
  (135/187)*A i + (52/187)*Y i

theorem blend_sum {I : Type} (A Y : I → ℝ) (S : Finset I) :
    edgeSum (blend A Y) S = (135/187)*edgeSum A S + (52/187)*edgeSum Y S := by
  simp only [blend, edgeSum, sum_add_distrib, ← mul_sum]

theorem active_envelope (C : Cover d x z) :
    (∑ i : d.StarIndex, envelope d C i.1) = ∑ i, envelope d C i := by
  have he := Finset.sum_subtype (p := fun v : d.tree.Child => (d.backGroup v).Nonempty)
    (F := inferInstanceAs (Fintype d.StarIndex))
    (univ.filter (fun v : d.tree.Child => (d.backGroup v).Nonempty))
    (by intro v; simp) (envelope d C)
  rw [← he]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro v _ hv
  have hn : ¬(d.backGroup v).Nonempty := by simpa using hv
  simp [envelope, hn]

theorem two_rounding (hs : G.IsSimple) (ho : edgeSum x univ = G.subtourLP)
    (C : Cover d x z) (owner : E → Option d.StarIndex) (hv : ValidOwner d.stars owner)
    (A Y : E ⊕ d.StarIndex → ℝ)
    (hA : A ∈ projectedFrameworkTwo G d.centers owner)
    (hY : Y ∈ projectedFrameworkTwo G d.centers owner)
    (ha : edgeSum A (nonremovableRepresentatives d.stars) =
        ((univ \ removableEdges d.stars).card:ℝ)/3)
    (hy : edgeSum Y (nonremovableRepresentatives d.stars) =
        edgeSum x (univ \ removableEdges d.stars)/2)
    (hconn : ∀ i : d.StarIndex, (3*priceP/2)*(A (.inr i) - 1/3) +
      priceQ*(Y (.inr i) - edgeSum x (d.stars i)/2) ≤ envelope d C i.1)
    (hdef : ∀ i : d.StarIndex,
      (3*priceP/2)*((d.stars i).card - 1 - edgeSum A (starRepresentatives d.stars i) - 1/3) +
      priceQ*((d.stars i).card - 1 - edgeSum Y (starRepresentatives d.stars i) -
        edgeSum x (d.stars i)/2) ≤ envelope d C i.1) : RawTwo d C := by
  have hconv : Convex ℝ (projectedFrameworkTwo G d.centers owner) := by
    rw [projectedFrameworkTwo_eq_oddJoinPolytope]
    exact convex_convexHull ℝ _
  have hmix : blend A Y ∈ projectedFrameworkTwo G d.centers owner :=
    hconv hA hY (by norm_num : (0:ℝ) ≤ 135/187) (by norm_num : (0:ℝ) ≤ 52/187) (by norm_num)
  have hcompleted := completeRewardLoops_feasible edmondsJohnson_proved G d.stars d.centers owner hs
    d.dfs_removable_system hv hmix
  have ht := frameworkTwo_tsp_bound G d.stars d.centers owner hs d.dfs_removable_system hv hcompleted
  change (G.tsp:ℝ) ≤ certificate d.stars (completeRewardLoops d.stars (blend A Y)) at ht
  rw [dfs_completed_certificate,blend_sum,ha,hy] at ht
  have hl (i : d.StarIndex) :
      (187)*max (blend A Y (.inr i))
        ((d.stars i).card-1-edgeSum (blend A Y) (starRepresentatives d.stars i)) ≤
      priceP/2 + (priceQ/2)*edgeSum x (d.stars i) + envelope d C i.1 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 187),blend_sum]
    have h1 := hconn i
    have h2 := hdef i
    unfold priceP priceQ at h1 h2 ⊢
    unfold blend
    apply max_le <;> linarith only [h1,h2]
  have hsum := sum_le_sum (s:=univ) fun i _ => hl i
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    active_envelope] at hsum
  have hmass : edgeSum x (univ \ removableEdges d.stars) + (∑ i, edgeSum x (d.stars i)) =
      G.subtourLP := by
    rw [← ho]
    have he : edgeSum x (removableEdges d.stars) = ∑ i, edgeSum x (d.stars i) :=
      sum_biUnion (fun i _ j _ hij => d.dfs_removable_system.2.1 i j hij)
    rw [← he]
    exact sum_sdiff (subset_univ _)
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨d.tree.root⟩
  have hc := stars_plus_nonremovable d
  have hc' : (Fintype.card d.StarIndex:ℝ) + (univ \ removableEdges d.stars).card + 1 =
      (Fintype.card V:ℝ) := by
    exact_mod_cast (show Fintype.card d.StarIndex + (univ \ removableEdges d.stars).card + 1 =
      Fintype.card V by omega)
  unfold RawTwo
  unfold priceP priceQ at hsum ⊢
  linarith only [ht,hsum,hmass,hc']
end TSP.Balanced
namespace TSP.Balanced
open TSP.Charged (Projection Winner backs link_geometry winner_cap excess)
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Manuscript20261020 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

theorem raw_two (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1) (ho : edgeSum x univ = G.subtourLP)
    (Z : Projection d x₀ x z) (C : Cover d x z) : RawTwo d C := by
  have hn : 2 ≤ Fintype.card V := by have h := hc.1; omega
  have hp : 0 < priceP := by unfold priceP; norm_num
  have hq : 0 ≤ priceQ := by unfold priceQ; norm_num
  obtain ⟨owner,hv⟩ := exists_validOwner d.stars d.dfs_removable_system.2.1
  obtain ⟨root,hr,_⟩ := root_star_exists d hc (twoVertexConnected_min_degree G hs hc _)
  obtain ⟨Y,hY,htree,hback,hconn,_⟩ := exists_preliminary_Q d hs x hx hn hb owner hv
  let δ : d.StarIndex → ℝ := fun i => inc d C i.1
  let A := generalPoint d owner root x δ
  have hadm : AdmissibleAdjustment d x δ :=
    coveredPIncrease_admissible d hs x z hx hn hb Z.mass priceP priceQ hp hq C
  have hA : A ∈ projectedFrameworkTwo G d.centers owner := by
    have h := enlargedRepairPoint_feasible d hs hc owner hv root hr x hx hb δ hadm
    exact h
  have hext (v) : extendNonrootRepairs d δ v = inc d C v :=
    coveredPIncrease_extension d hs x z hx hn hb Z.mass priceP priceQ hp hq C v
  apply two_rounding d hs ho C owner hv A Y hA hY
  · unfold edgeSum nonremovableRepresentatives
    rw [sum_map]
    have hA' (e) (he : e ∈ univ \ removableEdges d.stars) : A (.inl e) = 1/3 := by
      unfold A
      rw [generalPoint_rep]
      exact repairedNonloopPoint_nonremovable d x δ he
    simp only [Function.Embedding.inl_apply]
    rw [sum_congr rfl hA',sum_const,nsmul_eq_mul]
    ring
  · unfold edgeSum nonremovableRepresentatives
    rw [sum_map]
    have hy (e) (he : e ∈ univ \ removableEdges d.stars) : Y (.inl e) = x e/2 := by
      rw [d.nonremovable_eq_inactive_treeEdges] at he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      have h0 := coveredPIncrease_inactive d hs x z hx hn hb Z.mass priceP priceQ hp hq C v
        (mem_filter.mp hv).2
      have hz : edgeSum x (d.backGroup v) = 0 := by
        rw [not_nonempty_iff_eq_empty.mp (mem_filter.mp hv).2,edgeSum,sum_empty]
      have hd := degreeExcess_nonnegative G hx hn (d.tree.parent v)
      have hh : survivingExcess d x v = 0 := by
        unfold survivingExcess
        rw [hz,max_eq_right (by linarith)]
      rw [htree]
      linarith only [(preliminaryQIncrease_bounds d hs hx hb v).1,
        (preliminaryQIncrease_bounds d hs hx hb v).2.2.2,hh]
    simp only [Function.Embedding.inl_apply]
    rw [sum_congr rfl hy,sum_div]
  · intro i
    have hfloor := fixedQ_connector_floor_bound d hs x z hx hn hb Z.mass Y hconn priceQ hq i
    rw [envelope,if_pos i.2]
    apply le_max_of_le_right
    by_cases hi : d.tree.parent i.1 = d.tree.root
    · rw [dif_neg (not_not.mpr hi)]
      rw [fixedCoverFloor,if_pos hi] at hfloor
      have hh := ((projected_necessary G d.centers owner hA).1 (.inr i)).2
      unfold priceP priceQ at *
      linarith only [hfloor,hh]
    rw [dif_pos hi]
    let v : d.tree.Child := ⟨d.tree.parent i.1,hi⟩
    change _ ≤ if v ∈ projectionLinks d x then max (usual d x z i.1) (receive d C v)
      else usual d x z i.1
    have htau : starTau d x i = tau (edgeSum x (d.group i.1)) (degreeExcess G x (d.tree.parent i.1)) := by
      unfold starTau eta
      rw [loopless_degree_eq_cut G hs.1,group_mass_eq_tree_add_backs]
      rfl
    have handle (h : A (.inr i) ≤ 1/3 + 2/3*starTau d x i) :
        3*priceP/2*(A (.inr i) - 1/3) + priceQ*(Y (.inr i) - edgeSum x (d.stars i)/2) ≤
        if v ∈ projectionLinks d x then max (usual d x z i.1) (receive d C v) else usual d x z i.1 := by
      have hu : 3*priceP/2*(A (.inr i) - 1/3) + priceQ*(Y (.inr i) - edgeSum x (d.stars i)/2) ≤
          usual d x z i.1 := by
        rw [usual,← htau]
        linarith only [hfloor,mul_le_mul_of_nonneg_left h hp.le]
      split
      · exact hu.trans (le_max_left _ _)
      · exact hu
    have hir : i ≠ root := fun h => hi (h ▸ hr)
    have hcount : 0 < childCount d (d.centers i) :=
      card_pos.mpr ⟨i.1,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    by_cases hun : childCount d (d.centers i) = 1
    · have hpc := enlarged_connector_one_child d hs owner hv root x hx hb δ hadm i hir v rfl hun
      rw [hext] at hpc
      rcases le_total (max (inc d C v - outgoingBackMass d x v) 0) (starTau d x i) with h|h
      · rw [max_eq_left h] at hpc
        exact handle hpc
      by_cases hpos : outgoingBackMass d x v < inc d C v
      · rw [max_eq_right h,max_eq_left (sub_nonneg.mpr hpos.le)] at hpc
        have hl := coveredPIncrease_export_link d hs x z hx hn hb Z.mass priceP priceQ hp hq C v hun hpos
        rw [if_pos hl]
        apply le_max_of_le_right
        have hlink := fixedQ_link_connector d hs x z hx hn hb Z.mass Y hconn i v rfl hl
        have hd := degreeExcess_nonnegative G hx hn (d.centers i)
        rw [hlink,receive]
        change A (.inr i) ≤ _ at hpc
        unfold priceP priceQ at *
        linarith only [hpc,hd]
      · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hpos)),max_eq_left (show 0 ≤ starTau d x i from tau_nonneg _ _)] at hpc
        exact handle hpc
    · exact handle (enlarged_connector_many_children d hs owner hv root x hx hb δ hadm i hir (by omega))
  · intro i
    rw [envelope, if_pos i.2]
    apply le_max_of_le_left
    have h := generalP_deficit d owner root x δ i
    rw [hext] at h
    have hy := raisedQ_deficit d x (preliminaryQIncrease d x) Y htree hback i
    unfold deficit A
    rw [hy]
    linarith only [congrArg (fun t : ℝ => priceP*t) h]
#print axioms raw_two
end TSP.Balanced
namespace TSP.Balanced
open TSP.Charged (Projection Winner backs link_geometry winner_cap excess)
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

noncomputable def fee (k : ℕ) : ℝ := max 0 (38-180/max 1 ((k:ℝ)-1))

theorem fee_mono : Monotone fee := by
  intro a b hab
  unfold fee
  exact max_le_max le_rfl (sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (max_le_max le_rfl (sub_le_sub_right (Nat.cast_le.mpr hab) 1))) _)

theorem fee_zero {k : ℕ} (h : k ≤ 5) : fee k = 0 := by
  have h1 := fee_mono h
  have h2 : fee 5 = 0 := by norm_num [fee]
  exact le_antisymm (h1.trans h2.le) (le_max_left _ _)

theorem vertex_prices (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    (hn : 2 ≤ Fintype.card V) (hw : Winner d x) (C : Cover d x z) (p : V → ℝ)
    (hp : ∀ v, fee (G.intDegree univ v) ≤ p v) :
    totalH d C ≤ (∑ v, p v) - p d.tree.root := by
  let a := fun i : d.tree.Child => d.tree.parent i
  have hs' (i) (hi : i ∈ C.matching) : SurvivingPositive d x i :=
    survivingExcess_positive d x i (mem_filter.mp (C.link_subset hi)).2.2.1
  have hinj : Set.InjOn a (C.matching : Set d.tree.Child) :=
    fun i hi j hj h => surviving_centers_unique d hs hx hn i j (hs' i hi) (hs' j hj) h
  have hn' : d.tree.root ∉ C.matching.image a := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact (mem_filter.mp (C.link_subset hi)).2.1 he
  have hsum := sum_le_sum_of_subset_of_nonneg (subset_univ (insert d.tree.root (C.matching.image a)))
    (f:=p) (fun v _ _ => (le_max_left _ _).trans (hp v))
  rw [sum_insert hn',sum_image hinj] at hsum
  refine le_trans ?_ (show (∑ i ∈ C.matching, p (a i)) ≤ _ by linarith only [hsum])
  apply sum_le_sum
  intro i hi
  have hdeg : (d.backGroup i).card + 2 ≤ G.intDegree univ (a i) := by
    have h := dfs_degree_partition d (d.tree.parent i)
    rw [if_neg (mem_filter.mp (C.link_subset hi)).2.1] at h
    have h1 : 1 ≤ childCount d (d.tree.parent i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have h2 := backGroup_card_le_incoming d i
    unfold a
    omega
  refine le_trans ?_ ((fee_mono hdeg).trans (hp _))
  rw [weight,max_comm]
  unfold fee
  apply max_le_max le_rfl
  have ht : 0 ≤ backs d i := Nat.cast_nonneg _
  have he : (((d.backGroup i).card + 2:ℕ):ℝ) - 1 = backs d i + 1 := by
    unfold backs
    push_cast
    ring
  rw [he,max_eq_right (by linarith : 1 ≤ backs d i + 1)]
  have h := link_geometry d hs hx hb hw i (C.link_subset hi)
  rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < backs d i + 1)]
  unfold linkValue priceP priceQ
  linarith only [h]

theorem root_discount (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    (hw : Winner d x) (Z : Projection d x₀ x z) (C : Cover d x z) :
    totalH d C ≤ (2)*((d.backEdges.card:ℝ)+1-G.intDegree univ d.tree.root) := by
  obtain ⟨i,hi,_⟩ := root_star_exists d hc (twoVertexConnected_min_degree G hs hc _)
  have hcard := root_star_card d hc i hi
  change (d.group i.1).card = _ at hcard
  rw [group_card] at hcard
  have hh : backs d i.1 + 1 = (G.intDegree univ d.tree.root:ℝ) := by unfold backs; exact_mod_cast hcard
  have hdis : i.1 ∉ C.matching ∪ C.matching.image (unaryNext d) := by
    intro ha
    rcases mem_union.mp ha with h|h
    · exact (mem_filter.mp (C.link_subset h)).2.1 hi
    · obtain ⟨j,hj,hji⟩ := mem_image.mp h
      change d.tree.parent i.1 = d.tree.root at hi
      rw [← hji, projectionLinks_parent d x j (C.link_subset hj)] at hi
      exact j.2 hi
  have hh' := sum_le_sum_of_subset_of_nonneg
    (subset_univ (insert i.1 (C.matching ∪ C.matching.image (unaryNext d))))
    (f:=backs d) (fun v _ _ => Nat.cast_nonneg _)
  rw [sum_insert hdis,sum_union (matching_inj d C).2,sum_image (matching_inj d C).1, ← sum_add_distrib] at hh'
  have hsum : (∑ j, backs d j) = (d.backEdges.card:ℝ) := by
    have h := sum_backGroup_mass d (fun _ => (1:ℝ))
    simp only [edgeSum,sum_const,nsmul_eq_mul,mul_one] at h
    exact h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (∑ j ∈ C.matching,
    (backs d j + backs d (unaryNext d j))) ≤ _ by linarith only [hh',hsum,hh]) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  exact sum_le_sum fun j hj => (link_price d hs hx hb hw j (C.link_subset hj)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (receiver_back d hs hb Z C j hj)) (by norm_num))
end TSP.Balanced
namespace TSP.BalancedGlue
open Graph Chapter06 Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

noncomputable def saving (n : ℕ) : ℝ := if n = 2 then 146 else 150
def Good (G : Graph V E) : Prop :=
  ∃ c : E → ℕ, G.IsTour c ∧
    187 * (tourLength c : ℝ) ≤ 204*G.subtourLP + 56*(Fintype.card V : ℝ) - saving (Fintype.card V)

theorem bridge (G : Graph V E) (hs : G.IsSimple) (hc : G.Connected)
    (hn : Fintype.card V = 2) : Good G := by
  refine ⟨fun _ => 2, doubledGraph_isTour G hc, ?_⟩
  have hcard := simple_edge_card_le_one G hs hn.le
  have hlen : (tourLength (fun _ : E => 2) : ℝ) ≤ 2 := by
    simp only [tourLength, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_left (by norm_num) (by exact_mod_cast hcard)
  have hlp := subtourLP_ge_card G hc hn.ge
  rw [hn] at hlp ⊢
  norm_num [saving] at hlp ⊢
  linarith

theorem cycle (G : Graph V E) (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hd : ∀ v, G.intDegree Finset.univ v = 2) : Good G := by
  obtain ⟨ht, he⟩ := degree_two_unit_tour G hc hd
  refine ⟨_,ht,?_⟩
  rw [he,saving,if_neg (show Fintype.card V ≠ 2 by omega)]
  have hn' : (3:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  linarith [subtourLP_ge_card G hc (by omega)]

theorem attach (G : Graph V E) (hs : G.IsSimple) (hc : G.Connected)
    (A : Finset V) (r : V) (hA : G.AttachedAt A r)
    (hl : Good (G.inducedSubgraph A)) (hr : Good (G.inducedSubgraph (otherPiece A r))) : Good G := by
  obtain ⟨c, hct, hlen⟩ := hl
  obtain ⟨c', hct', hlen'⟩ := hr
  refine ⟨gluePieceTours G A (otherPiece A r) c c',
    gluePieceTours_isTour G A (otherPiece A r) r hA.1 (Finset.mem_insert_self _ _)
      (pieces_union A r) hct hct', ?_⟩
  rw [gluePieceTours_length, Nat.cast_add]
  have hlp := articulation_subtourLP_add G hs hc A r hA
  have hcard := Finset.card_union_add_card_inter A (otherPiece A r)
  rw [pieces_union, pieces_inter A r hA.1, Finset.card_univ, Finset.card_singleton] at hcard
  have hreal : (Fintype.card V : ℝ) + 1 = (A.card : ℝ) + (otherPiece A r).card := by
    exact_mod_cast hcard
  simp only [Fintype.card_coe] at hlen hlen'
  have hlo (n : ℕ) : (146 : ℝ) ≤ saving n := by unfold saving; split <;> norm_num
  have hup (n : ℕ) : saving n ≤ (150 : ℝ) := by unfold saving; split <;> norm_num
  linarith only [hlo A.card,hlo (otherPiece A r).card,hup (Fintype.card V),hreal,hlen,hlen',hlp]

def PositiveBlocks : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Graph V E), G.IsSimple → IsTwoVertexConnected G →
      ∀ x : E → ℝ, x ∈ G.subtourPolytope.extremePoints ℝ → (∀ e, 0 < x e) →
        edgeSum x Finset.univ = G.subtourLP → Good G

theorem connected (hb : PositiveBlocks) (G : Graph V E) (hs : G.IsSimple)
    (hc : G.Connected) (hn : 2 ≤ Fintype.card V) : Good G := by
  have claim : ∀ n : ℕ, ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Graph V E), Fintype.card V + Fintype.card E = n → G.IsSimple → G.Connected →
      2 ≤ Fintype.card V → Good G := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E _ _ _ _ G hn hs hc hsize
      by_cases hsmall : Fintype.card V ≤ 2
      · exact bridge G hs hc (by omega)
      · obtain ⟨x, hx, ho⟩ := exists_optimal_extreme_subtour G hc
        by_cases hp : ∀ e, 0 < x e
        · by_cases htwo : IsTwoVertexConnected G
          · exact hb V E G hs htwo x hx hp ho
          · obtain ⟨r, A, hA, hsizeA, hltA, hsizeB, hltB⟩ :=
              exists_articulation_split G hc (by omega) htwo
            have heA : (G.insideEdges A).card ≤ Fintype.card E := by
              simpa using Finset.card_le_card (Finset.subset_univ (G.insideEdges A))
            have heB : (G.insideEdges (otherPiece A r)).card ≤ Fintype.card E := by
              simpa using Finset.card_le_card (Finset.subset_univ (G.insideEdges (otherPiece A r)))
            have hleft := ih (A.card + (G.insideEdges A).card) (by omega)
              A (G.insideEdges A) (G.inducedSubgraph A) (by simp)
              (induced_simple G hs A) (attached_connected G A r hA hx.1) (by simpa)
            have hright := ih ((otherPiece A r).card + (G.insideEdges (otherPiece A r)).card) (by omega)
              (otherPiece A r) (G.insideEdges (otherPiece A r)) (G.inducedSubgraph (otherPiece A r)) (by simp)
              (induced_simple G hs _) (attached_connected G _ r (otherPiece_attached G A r hA) hx.1) (by simpa)
            exact attach G hs hc A r hA hleft hright
        · have hne : positiveSupport x ≠ Finset.univ := by
            intro heq
            apply hp
            intro e
            have h : e ∈ positiveSupport x := heq ▸ Finset.mem_univ e
            exact (Finset.mem_filter.mp h).2
          have hlt : (positiveSupport x).card < Fintype.card E := by
            simpa using Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)
          have hcon : (G.restrictTo (positiveSupport x)).Connected := by
            rw [Connected, restrict_connected, includeEdges_univ]
            exact positiveSupport_connected G hc.1 hx.1
          obtain ⟨c, hct, hlen⟩ := ih (Fintype.card V + (positiveSupport x).card) (by omega)
            V (positiveSupport x) (G.restrictTo (positiveSupport x)) (by simp)
            (restrict_simple G hs _) hcon hsize
          refine ⟨extendMultiplicity (positiveSupport x) c, extendMultiplicity_isTour G _ c hct, ?_⟩
          rw [extendMultiplicity_length]
          rwa [positiveSupport_optimal G hc hx.1 ho] at hlen
  exact claim _ V E G rfl hs hc hn

end TSP.BalancedGlue
namespace TSP.Balanced
open TSP.Charged (Projection Winner backs link_geometry winner_cap excess)
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/- Two simultaneous upper bounds, with the same LP and an arbitrary designated root. -/
set_option maxHeartbeats 2000000 in
theorem root_costs [LinearOrder E] (G : Graph V E) (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (x₀ : E → ℝ) (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ)
    (hpos : ∀ e, 0 < x₀ e) (ho : edgeSum x₀ univ = G.subtourLP)
    (p : V → ℝ) (hp : ∀ v, fee (G.intDegree univ v) ≤ p v) (r : V) :
    (187*(G.tsp:ℝ) ≤ 206*G.subtourLP+52*(Fintype.card V:ℝ)-142+
      1*((∑ v, p v)-p r)) ∧
    (187*(G.tsp:ℝ) ≤ 204*G.subtourLP+56*(Fintype.card V:ℝ)-146-
      2*((G.intDegree univ r:ℝ)-1)) := by
  obtain ⟨x,hx,hbox,hopt,hdom,_⟩ := dominating_capped_sparse_optimum G hs hc hext hpos ho
  have hsp := TSP.Charged.sparse_positive hs hext hpos hc.1
  rw [ho] at hsp
  let d := scoredDFS G x hs hc.2.1 r
  have hn : 2 ≤ Fintype.card V := by have hn := hc.1; omega
  have hb := fun e => (hbox e).2
  have hpriority := scoredDFS_unit_priority G x hs hc.2.1 r hb
  have hw := winner_cap G x hs hc.2.1 r hx hb
  obtain ⟨z,Z,⟨C⟩⟩ := project_and_match d hs hx hb hdom hn hpriority
  have ht := two_estimate d hs hc hx hb hopt Z C (raw_two d hs hc hx hb hopt Z C)
  have hr := rebate_nonneg d hs hx hb C
  have hD := root_discount d hs hc hx hb hw Z C
  have hF := vertex_prices d hs hx hb hn hw C p hp
  have hid : (d.backEdges.card:ℝ) + Fintype.card V = (Fintype.card E:ℝ)+1 := by
    exact_mod_cast back_edges_card_identity d
  have he : d.tree.root = r := rfl
  rw [he] at hD hF
  unfold TSP.Charged.excess at ht
  constructor
  · linarith only [hF,ht,hr]
  · linarith only [hD,ht,hr,hsp,hid]

theorem surplus_blocks : BalancedGlue.PositiveBlocks := by
  intro V E _ _ _ dec
  letI ord : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  have eqdec : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst dec
  intro G hs hc x₀ hext hpos ho
  by_cases hd : ∀ v, G.intDegree univ v = 2
  · exact BalancedGlue.cycle G hc.2.1 hc.1 hd
  obtain ⟨r,hr⟩ := G.exists_degree_three_root hs hc hd
  have h := (root_costs G hs hc x₀ hext hpos ho (fun v => fee (G.intDegree univ v))
    (fun _ => le_rfl) r).2
  obtain ⟨c,ht,hl⟩ := tsp_attained G hc.2.1
  refine ⟨c,ht,?_⟩
  have hn := hc.1
  rw [hl,BalancedGlue.saving,if_neg (show Fintype.card V ≠ 2 by omega)]
  linarith only [h,show (3:ℝ) ≤ G.intDegree univ r by exact_mod_cast hr]
end TSP.Balanced
namespace TSP.MathlibInterface
open TSP.Balanced Classical
variable {V : Type} [Fintype V] [DecidableEq V]
theorem balanced_tour (G : SimpleGraph V) (hc : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    ∃ c : Edge G → ℕ, IsTour G c ∧ 187*(tourLength G c:ℝ) ≤
      260*subtourLP G - 56*(subtourLP G - Fintype.card V) - 150 := by
  obtain ⟨c,ht,hlen⟩ := BalancedGlue.connected surplus_blocks (labelledGraph G)
    (labelledGraph_simple G) ((labelledGraph_connected G).mpr hc) (by omega)
  refine ⟨c,(isTour_iff G c).mpr ht,?_⟩
  rw [tourLength_eq,subtourLP_eq]
  rw [BalancedGlue.saving,if_neg (show Fintype.card V ≠ 2 by omega)] at hlen
  linarith only [hlen]
end TSP.MathlibInterface
