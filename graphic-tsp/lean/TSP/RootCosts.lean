import TSP.Prices
import TSP.Raw

namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/- Two simultaneous upper bounds, with the same LP and an arbitrary designated root. -/
set_option maxHeartbeats 2000000 in
theorem root_costs [LinearOrder E] (G : Graph V E) (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (x₀ : E → ℝ) (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ)
    (hpos : ∀ e, 0 < x₀ e) (ho : edgeSum x₀ univ = G.subtourLP)
    (p : V → ℝ) (hp : ∀ v, degreeCharge (G.intDegree univ v) ≤ p v) (r : V) :
    (9041*(G.tsp:ℝ) ≤ 9708*G.subtourLP+2816*(Fintype.card V:ℝ)-6966+
      20*((∑ v, p v)-p r)) ∧
    (325476*(G.tsp:ℝ) ≤ 347561*G.subtourLP+105230*(Fintype.card V:ℝ)-254630-
      1927*((G.intDegree univ r:ℝ)-1)) := by
  obtain ⟨x,hx,hbox,hopt,hdom,_⟩ := dominating_capped_sparse_optimum G hs hc hext hpos ho
  have hsp := sparse_positive hs hext hpos hc.1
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
  unfold excess at ht
  constructor
  · linarith only [hF,ht,hr]
  · linarith only [hD,ht,hr,hsp,hid]

theorem surplus_blocks : Surplus.PositiveBlocks := by
  intro V E _ _ _ dec
  letI ord : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  have eqdec : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst dec
  intro G hs hc x₀ hext hpos ho
  by_cases hd : ∀ v, G.intDegree univ v = 2
  · exact Surplus.cycle G hc.2.1 hc.1 hd
  obtain ⟨r,hr⟩ := G.exists_degree_three_root hs hc hd
  have h := (root_costs G hs hc x₀ hext hpos ho (fun v => degreeCharge (G.intDegree univ v))
    (fun _ => le_rfl) r).2
  obtain ⟨c,ht,hl⟩ := tsp_attained G hc.2.1
  refine ⟨c,ht,?_⟩
  have hn := hc.1
  rw [hl,Surplus.saving,if_neg (show Fintype.card V ≠ 2 by omega)]
  linarith only [h,show (3:ℝ) ≤ G.intDegree univ r by exact_mod_cast hr]
end TSP.Charged
