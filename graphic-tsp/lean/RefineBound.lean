import RefineCosts
import RefineGlue
namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
theorem weighted_blocks : WeightedGlue.PositiveBlocks := by
  intro V E _ _ _ dec
  letI ord : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  have eqdec : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst dec
  intro G hs hc x₀ hext hpos ho
  by_cases hd : ∀ v, G.intDegree univ v = 2
  · exact WeightedGlue.cycle G x₀ hc.2.1 hc.1 hd
  obtain ⟨x,hx,hbox,hopt,hdom,_⟩ := dominating_capped_sparse_optimum G hs hc hext hpos ho
  obtain ⟨r,hrest⟩ := weighted_assemble V E G hs hc hd x₀ x hext hpos ho hx hbox hopt hdom
  let d := scoredDFS G x hs hc.2.1 r
  have hb := fun e => (hbox e).2
  have hp := scoredDFS_unit_priority G x hs hc.2.1 r hb
  have hn : 2 ≤ Fintype.card V := by have ht := hc.1; omega
  obtain ⟨z,pr,_⟩ := project_and_match d hs hx hb hdom hn hp
  obtain ⟨owner,hv⟩ := exists_validOwner d.stars d.dfs_removable_system.2.1
  obtain ⟨root,hr,_⟩ := root_star_exists d hc (twoVertexConnected_min_degree G hs hc _)
  obtain ⟨C,Y,R,Z,m,a,ha,hphys⟩ := physical_three d hs hc hx hn hb hopt pr owner hv root hr
  have hm := hrest z pr C owner root Y R Z m a hn hb hv hr ha
  have hrank := pair_rank d hs hext hpos hx hb hdom hc.1 hp pr C C.matching (Subset.refl _)
  rw [ho] at hrank
  have hsum : WeightedGlue.loss x₀ = ∑ e, max (1-20000*x₀ e) 0 := by
    unfold WeightedGlue.loss edgeSum
    apply sum_congr rfl
    intro e _
    exact ite_eq_left (hpos e)
  unfold weightedAllowance labelSum priceP excess at hm
  have htwo := two_estimate d hs hc hx hb hopt pr C (raw_two d hs hc hx hb hopt pr C)
  have hreb := rebate_nonneg d hs hx hb C
  obtain ⟨c,ht,hl⟩ := tsp_attained G hc.2.1
  refine ⟨c,ht,?_⟩
  rw [hl, WeightedGlue.saving, ite_eq_right (show Fintype.card V ≠ 2 by have h := hc.1; omega)]
  unfold priceP priceQ excess at hphys
  rw [hsum]
  unfold excess at htwo
  linarith only [hphys,hm,hrank,htwo,hreb,over_nonneg d x]

end TSP.Charged
namespace TSP.MathlibInterface
open Charged WeightedGlue
variable {V : Type} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 5000000

/-- The original-edge correction, ignoring entries equal to zero. -/
noncomputable def tinyCost (G : SimpleGraph V) (x : Edge G → ℝ) : ℝ :=
  ∑ e, if 0 < x e then max (1-20000*x e) 0 else 0

/-- Every optimal extreme point gives a bound, retaining the LP excess. -/
theorem weighted_graphic_bound (G : SimpleGraph V) (hc : G.Connected)
    (hn : 3 ≤ Fintype.card V) (x : Edge G → ℝ)
    (hx : x ∈ {y | SubtourFeasible G y}.extremePoints ℝ)
    (ho : lpCost G x = subtourLP G) :
    38759526679*(tsp G:ℝ) ≤ 53709604756*subtourLP G - 30177094554 -
      1461504*(subtourLP G-Fintype.card V) + 346173*tinyCost G x := by
  have hf : {y | SubtourFeasible G y} = (labelledGraph G).subtourPolytope := by
    ext y
    exact subtourFeasible_iff G y
  rw [hf] at hx
  rw [lpCost_eq,subtourLP_eq] at ho
  obtain ⟨c,ht,hlen⟩ := WeightedGlue.connected weighted_blocks (labelledGraph G)
    (labelledGraph_simple G) ((labelledGraph_connected G).mpr hc) (by omega) x hx ho
  have htsp := Nat.cast_le (α:=ℝ) |>.mpr (tsp_le_tour G ((isTour_iff G c).mpr ht))
  rw [tourLength_eq] at htsp
  rw [← subtourLP_eq, WeightedGlue.saving, ite_eq_right (show Fintype.card V ≠ 2 by omega)] at hlen
  change 38759526679*(Graph.tourLength c:ℝ) ≤ 53709604756*subtourLP G - 30177094554 -
      1461504*(subtourLP G-Fintype.card V) + 346173*tinyCost G x at hlen
  linarith only [hlen,htsp]

theorem separated_graphic_bound (G : SimpleGraph V) (hc : G.Connected)
    (hn : 3 ≤ Fintype.card V) (x : Edge G → ℝ)
    (hx : x ∈ {y | SubtourFeasible G y}.extremePoints ℝ)
    (ho : lpCost G x = subtourLP G)
    (hsep : ∀ e, 0 < x e → 1/20000 ≤ x e) :
    38759526679*(tsp G:ℝ) ≤ 53709604756*subtourLP G - 30177094554 ∧
    (tsp G:ℝ)/subtourLP G < 53709604756/38759526679 ∧
    (53709604756:ℝ)/38759526679 < 100643/72629 := by
  have hz : tinyCost G x = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    split
    · rename_i hp
      exact max_eq_right (by linarith only [hsep e hp])
    · rfl
  have hw := weighted_graphic_bound G hc hn x hx ho
  rw [hz] at hw
  have hn' : 2 ≤ Fintype.card V := by omega
  have hl := subtourLP_ge_card G hc hn'
  refine ⟨by linarith only [hw,hl], (div_lt_iff₀ (subtourLP_pos G hc hn')).mpr ?_, by norm_num⟩
  linarith only [hw,hl]

end TSP.MathlibInterface

#print axioms TSP.MathlibInterface.weighted_graphic_bound
#print axioms TSP.MathlibInterface.separated_graphic_bound
