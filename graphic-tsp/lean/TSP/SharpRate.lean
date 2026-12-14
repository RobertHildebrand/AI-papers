import TSP.PhysicalThree

/- Proof boundary for the exact coefficient. The article gives a proposed
   derivation of RoleEstimate from GST and the independent rational check.
   There is no Lean proof of RoleEstimate here. -/
set_option maxHeartbeats 3500000
namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset SharpGlue
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

def Paid (x₀ : E → ℝ) (C : Cover d x z) (W : ℝ) : Prop :=
  ∃ J ⊆ C.matching, ∃ net : d.tree.Child → ℝ,
    W ≤ priceP-4+(216+20720/519)*excess G-12*allOverage d x +
      4*((d.backEdges.card:ℝ) - ∑ i ∈ J, (backs d i + backs d (unaryNext d i))) -
      (41/519)*(∑ i ∈ C.matching \ J, weight d x i) + ∑ i ∈ J, net i ∧
    ∀ i ∈ J, net i + (41/519)*weight d x i ≤
      4*(backs d i + backs d (unaryNext d i)) + 2*(flag d x₀ z i + flag d x₀ z (unaryNext d i))

def RoleEstimate : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
      (G : Graph V E), ∀ (hs : G.IsSimple) (hc : IsTwoVertexConnected G),
      (¬ ∀ v, G.intDegree Finset.univ v = 2) →
      ∀ x₀ x : E → ℝ, x₀ ∈ G.subtourPolytope.extremePoints ℝ → (∀ e, 0 < x₀ e) →
        edgeSum x₀ univ = G.subtourLP → ∀ (hx : G.SubtourFeasible x),
        (∀ e, 0 < x e ∧ x e ≤ 1) → edgeSum x univ = G.subtourLP →
        (∀ e, min (x₀ e) 1 ≤ x e) → ∃ r : V,
        let d := scoredDFS G x hs hc.2.1 r
        ∀ z, Projection d x₀ x z → ∀ (C : Cover d x z) (owner : E → Option d.StarIndex)
          (rootStar : d.StarIndex) (Y R Z : E ⊕ d.StarIndex → ℝ) (m : d.StarIndex → ℝ)
          (a : GatedDrops d) (hn : 2 ≤ Fintype.card V) (hb : ∀ e, x e ≤ 1),
          ValidOwner d.stars owner → d.centers rootStar = d.tree.root →
          Simultaneous d hx hn hb C owner rootStar Y R Z m a →
          Paid d x₀ C (actualCost d C owner rootStar R m a)

theorem paid_bound (hs : G.IsSimple) (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ)
    (hpos : ∀ e, 0 < x₀ e) (ho : edgeSum x₀ univ = G.subtourLP)
    (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1) (hdom : ∀ e, min (x₀ e) 1 ≤ x e)
    (hn : 3 ≤ Fintype.card V)
    (hp : ∀ v : d.tree.Child, ∀ e ∈ d.group v, x e = 1 → x (d.treeEdge v) = 1)
    (pr : Projection d x₀ x z) (C : Cover d x z) (W : ℝ) (h : Paid d x₀ C W) :
    W ≤ priceP + 4*((Fintype.card V:ℝ)-3) + (212+20720/519)*excess G
      -10*allOverage d x - (41/519)*totalH d C := by
  obtain ⟨J,hJ,u,hu,hpaid⟩ := h
  have hr := pair_rank d hs hext hpos hx hb hdom hn hp pr C J hJ
  rw [ho] at hr
  have ha := sum_le_sum hpaid
  rw [sum_add_distrib, ← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at ha
  have hm := sum_sdiff (f:=weight d x) hJ
  unfold totalH excess
  unfold excess at hu
  linarith only [ha,hm,hu,hr]

theorem sharp_blocks (h : RoleEstimate) : SharpGlue.PositiveBlocks := by
  intro V E _ _ _ dec
  letI ord : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  have eqdec : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst dec
  intro G hs hc x₀ hext hpos ho
  by_cases hd : ∀ v, G.intDegree univ v = 2
  · exact SharpGlue.cycle G hc.2.1 hc.1 hd
  obtain ⟨x,hx,hbox,hopt,hdom,_⟩ := dominating_capped_sparse_optimum G hs hc hext hpos ho
  obtain ⟨r,hrest⟩ := h V E G hs hc hd x₀ x hext hpos ho hx hbox hopt hdom
  let d := scoredDFS G x hs hc.2.1 r
  have hb := fun e => (hbox e).2
  have hp := scoredDFS_unit_priority G x hs hc.2.1 r hb
  have hn : 2 ≤ Fintype.card V := by have ht := hc.1; omega
  obtain ⟨z,pr,_⟩ := project_and_match d hs hx hb hdom hn hp
  obtain ⟨owner,hv⟩ := exists_validOwner d.stars d.dfs_removable_system.2.1
  obtain ⟨root,hr,_⟩ := root_star_exists d hc (twoVertexConnected_min_degree G hs hc _)
  obtain ⟨C,Y,R,Z,m,a,ha,hphys⟩ := physical_three d hs hc hx hn hb hopt pr owner hv root hr
  have hm := hrest z pr C owner root Y R Z m a hn hb hv hr ha
  have hW := paid_bound d hs hext hpos ho hx hb hdom hc.1 hp pr C _ hm
  have htwo := two_estimate d hs hc hx hb hopt pr C (raw_two d hs hc hx hb hopt pr C)
  have hreb := rebate_nonneg d hs hx hb C
  obtain ⟨c,ht,hl⟩ := tsp_attained G hc.2.1
  refine ⟨c,ht,?_⟩
  rw [hl, SharpGlue.saving, if_neg (show Fintype.card V ≠ 2 by have h := hc.1; omega)]
  unfold priceP priceQ excess at hphys
  unfold priceP excess at hW
  unfold excess at htwo
  linarith only [hphys,hW,htwo,hreb,over_nonneg d x]

end TSP.Charged

namespace TSP.MathlibInterface
open Charged
variable {V : Type} [Fintype V] [DecidableEq V]
theorem sharp_of_roles (h : RoleEstimate) (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    72629*(tsp G:ℝ) ≤ 100643*subtourLP G - (if Fintype.card V = 2 then 56028 else 56547) ∧
    (tsp G:ℝ)/subtourLP G < 100643/72629 ∧ (100643:ℝ)/72629 < 589484/425401 ∧
    (589484:ℝ)/425401 < 14524/10481 := by
  obtain ⟨c,ht,hlen⟩ := SharpGlue.connected (sharp_blocks h) (labelledGraph G)
    (labelledGraph_simple G) ((labelledGraph_connected G).mpr hc) hn
  have htsp := Nat.cast_le (α:=ℝ) |>.mpr (tsp_le_tour G ((isTour_iff G c).mpr ht))
  rw [tourLength_eq] at htsp
  rw [← subtourLP_eq] at hlen
  unfold SharpGlue.saving at hlen
  refine ⟨by linarith only [hlen,htsp], (div_lt_iff₀ (subtourLP_pos G hc hn)).mpr ?_, by norm_num⟩
  split at hlen <;> linarith only [hlen,htsp]

#print axioms sharp_of_roles
end TSP.MathlibInterface
