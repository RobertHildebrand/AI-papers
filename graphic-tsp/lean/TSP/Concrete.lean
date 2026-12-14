import TSP.PairRank
import TSP.BetterAffine

/- Conditional reduction with the actual DFS, projected vector, and signed cover.
   The two remaining tour inputs below are hypotheses, never axioms. -/
namespace TSP.Charged
open Graph Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset BetterAffine
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

noncomputable abbrev excess (G : Graph V E) := G.subtourLP - (Fintype.card V:ℝ)
noncomputable abbrev target (G : Graph V E) := 589484*G.subtourLP - excess G - 331206

def RawTwo (C : Cover d x z) : Prop :=
  (9041/20)*(G.tsp:ℝ) ≤ (9041/20+priceP/2)*((Fintype.card V:ℝ)-1) +
    priceQ/2*G.subtourLP + ∑ i, envelope d C i

def Hard (C : Cover d x z) : Prop :=
  58*excess G < Fintype.card V ∧
  9041*target G < 425401*(12524*G.subtourLP-2816*excess G-6966+20*(totalH d C-rebateH d C))

structure ThirdData (x₀ : E → ℝ) (C : Cover d x z) where
  J : Finset d.tree.Child
  subset : J ⊆ C.matching
  net : d.tree.Child → ℝ
  W : ℝ
  physical : (10481/30)*(G.tsp:ℝ) ≤ (4*(10481/30)/3+priceQ/9)*(Fintype.card V:ℝ) +
    priceQ*excess G/3 - 2*(priceP+priceQ+48)/3 + (2/3)*(W-priceP+415*excess G)
  roles : W ≤ priceP-4+(216+6067/152)*excess G-12*allOverage d x +
    4*((d.backEdges.card:ℝ) - ∑ i ∈ J, (backs d i + backs d (unaryNext d i))) -
    (3/38)*(∑ i ∈ C.matching \ J, weight d x i) + ∑ i ∈ J, net i
  pairs : ∀ i ∈ J, net i + (3/38)*weight d x i ≤
    4*(backs d i + backs d (unaryNext d i)) + 2*(flag d x₀ z i + flag d x₀ z (unaryNext d i))

theorem two_estimate (hs : G.IsSimple) (hc : IsTwoVertexConnected G) (hx : G.SubtourFeasible x)
    (hb : ∀ e, x e ≤ 1) (ho : edgeSum x univ = G.subtourLP)
    (Z : Projection d x₀ x z) (C : Cover d x z) (h : RawTwo d C) :
    9041*(G.tsp:ℝ) ≤ 12524*G.subtourLP-2816*excess G-6966+20*(totalH d C-rebateH d C) := by
  have he := envelope_sum d hs hc hx hb Z C
  rw [ho] at he
  unfold RawTwo priceP priceQ at h
  unfold priceP at he
  unfold excess
  linarith only [he,h]

theorem third_estimate (hs : G.IsSimple) (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ)
    (hpos : ∀ e, 0 < x₀ e) (ho : edgeSum x₀ univ = G.subtourLP)
    (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1) (hdom : ∀ e, min (x₀ e) 1 ≤ x e)
    (hn : 3 ≤ Fintype.card V)
    (hp : ∀ v : d.tree.Child, ∀ e ∈ d.group v, x e = 1 → x (d.treeEdge v) = 1)
    (Z : Projection d x₀ x z) (C : Cover d x z) (T : ThirdData d x₀ C) :
    10481*(G.tsp:ℝ) ≤ 14524*G.subtourLP-8166+(20*(6067/152)-576)*excess G -
       200*allOverage d x -20*(3/38)*totalH d C := by
  have hr := pair_rank d hs hext hpos hx hb hdom hn hp Z C T.J T.subset
  rw [ho] at hr
  have ha := sum_le_sum T.pairs
  rw [sum_add_distrib, ← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at ha
  have hm := sum_sdiff (f:=weight d x) T.subset
  have h1 := T.physical
  have h2 := T.roles
  unfold priceP priceQ excess at h1
  unfold priceP excess at h2
  unfold totalH excess
  linarith only [ha,hm,h1,h2,hr]

theorem concrete_block (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpos : ∀ e, 0 < x₀ e)
    (ho : edgeSum x₀ univ = G.subtourLP) (hx : G.SubtourFeasible x)
    (hb : ∀ e, x e ≤ 1) (hopt : edgeSum x univ = G.subtourLP)
    (hdom : ∀ e, min (x₀ e) 1 ≤ x e)
    (hsp : (Fintype.card E:ℝ) + G.subtourLP + 3 ≤ 3*(Fintype.card V:ℝ))
    (hp : ∀ v : d.tree.Child, ∀ e ∈ d.group v, x e = 1 → x (d.treeEdge v) = 1)
    (hw : Winner d x) (Z : Projection d x₀ x z) (C : Cover d x z)
    (h2 : RawTwo d C) (h3 : Hard d C → Nonempty (ThirdData d x₀ C)) : Good G := by
  have h := two_estimate d hs hc hx hb hopt Z C h2
  have hn := hc.1
  have hr := rebate_nonneg d hs hx hb C
  obtain ⟨c,ht,hl⟩ := tsp_attained G hc.2.1
  refine ⟨c,ht,?_⟩
  rw [hl,saving,if_neg (show Fintype.card V ≠ 2 by omega)]
  suffices 425401*(G.tsp:ℝ) ≤ target G by unfold target excess at this; linarith only [this]
  by_contra! hbad
  have hd : Hard d C := by
    constructor
    · have hu := matched_upper d hs hx hb hw Z C
      have hid : (d.backEdges.card:ℝ) + Fintype.card V = (Fintype.card E : ℝ) + 1 := by
        exact_mod_cast back_edges_card_identity d
      unfold target excess at hbad
      unfold excess at h ⊢
      linarith only [hbad,hsp,hid,h,hr,hu,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
    · linarith only [h,hbad]
  obtain ⟨T⟩ := h3 hd
  have hh := third_estimate d hs hext hpos ho hx hb hdom hn hp Z C T
  unfold target at hbad
  linarith only [hbad,hh,h,hr,over_nonneg d x]
end TSP.Charged
