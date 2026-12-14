import TSP.Improvements20261105.CoveredPArms
import TSP.Chapter06.RootBranch
import TSP.Reduction

namespace TSP.Charged
open Graph Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Manuscript20261020 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G)

noncomputable abbrev priceP : ℝ := 415/2
noncomputable abbrev priceQ : ℝ := 704/5
abbrev Cover (x z : E → ℝ) := ProjectedCoverWitness d x z priceP priceQ

structure Projection (x₀ x z : E → ℝ) : Prop where
  box : ∀ e, 0 ≤ z e ∧ z e ≤ x e
  tree : ∀ v, z (d.treeEdge v) = x (d.treeEdge v)
  mass : ∀ v, edgeSum z (d.backGroup v) = edgeSum x (d.backGroup v) -
    fixedRemoval d x (allFullOverrideTargets d x) v
  budget : edgeSum (fun e => x e - z e) univ ≤ 2 * (edgeSum x univ - (Fintype.card V : ℝ))
  parts : ∀ v, 1 < edgeSum z (d.backGroup v) → PartitionableVertex G x₀ (d.tree.parent v) →
    UnitPartCapacities G z (d.tree.parent v)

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
end TSP.Charged
