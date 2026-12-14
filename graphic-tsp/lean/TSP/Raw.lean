import TSP.TwoRounding
import TSP.Improvements20261105.FixedQLinkConnector
import TSP.Improvements20261105.CoveredPExport
import TSP.Improvements20261105.RaisedStarDeficits
import TSP.Chapter06.VertexConnectivity

set_option maxHeartbeats 1200000
namespace TSP.Charged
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
end TSP.Charged
