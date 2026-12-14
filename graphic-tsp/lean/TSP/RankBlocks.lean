import TSP.ExcessGlue
import TSP.RankCost
namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
theorem rank_blocks : ExcessGlue.PositiveBlocks := by
  intro V E _ _ _ dec
  let ord : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  have eqdec : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst dec
  intro G hs hc x₀ hext hpos ho
  by_cases hd : ∀ v, G.intDegree univ v = 2
  · exact ExcessGlue.cycle G hc.2.1 hc.1 hd
  obtain ⟨x,hx,hbox,hopt,hdom,_⟩ := dominating_capped_sparse_optimum G hs hc hext hpos ho
  obtain ⟨r,hrest⟩ := rank_assemble V E G hs hc hd x₀ x hext hpos ho hx hbox hopt hdom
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
  unfold rankAllowance labelSum priceP excess at hm
  obtain ⟨c,ht,hl⟩ := tsp_attained G hc.2.1
  refine ⟨c,ht,?_⟩
  rw [hl, ExcessGlue.saving, ite_eq_right (show Fintype.card V ≠ 2 by have h := hc.1; omega)]
  unfold priceP priceQ excess at hphys
  linarith only [hphys,hm,hrank,over_nonneg d x]
end TSP.Charged
