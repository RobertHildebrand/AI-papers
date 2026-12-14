import TSP.AffineReduction
import TSP.Sparsity
import TSP.Direct

/- The statement AnalyticInput below remains open. The general result in
   this file is a reduction, not a closed approximation theorem. -/
namespace TSP.Charged
open Graph Chapter05 Chapter06 Improvements20261105 AffineReduction Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- S and T count charged children. The internal pair sums are indexed by
    sources. Lf includes both allocated and paid leaves. K accounts for
    all terms outside the internal sum, including the component spending.
    All estimates are required on the very same block. -/
structure Accounting (G : Graph V E) (x₀ x : E → ℝ) where
  d : DFSData G
  priority : ∀ (v : d.tree.Child) e, e ∈ d.group v → x e = 1 → x (d.treeEdge v) = 1
  S : Finset d.tree.Child
  T : Finset d.tree.Child
  dis : Disjoint S T
  active : ∀ v ∈ S ∪ T, d.tree.parent v ≠ d.tree.root
  source : ∀ v ∈ S, SurvivingPositive d x v ∧ ¬PartitionableVertex G x₀ (d.tree.parent v)
  target : ∀ v ∈ T, DirectTest d x v
  pairs : Finset d.tree.Child
  cost : d.tree.Child → ℝ
  base : d.tree.Child → ℝ
  weight : d.tree.Child → ℝ
  extra : d.tree.Child → ℝ
  refund : d.tree.Child → ℝ
  H : ℝ
  Lf : ℝ
  W : ℝ
  K : ℝ
  a : ℝ
  weights : H = Lf + ∑ i ∈ pairs, weight i
  counted : (∑ i ∈ pairs, extra i) ≤ T.card
  local_bound : ∀ i ∈ pairs, cost i - refund i + (2/27)*weight i ≤ base i + 2*extra i
  incidence : W ≤ K + (∑ i ∈ pairs, cost i) - ∑ i ∈ pairs, refund i
  roles : K + (∑ i ∈ pairs, base i) ≤ 415/2 - 4 +
    1276/5 * (G.subtourLP - Fintype.card V) - 12*allOverage d x +
    4*d.backEdges.card + 2*S.card - (2/27)*Lf
  restore : a ≤ W - 415/2 + 415*(G.subtourLP - Fintype.card V)
  three : (10481/30)*(G.tsp:ℝ) ≤
    (4*(10481/30)/3+(704/5)/9)*(Fintype.card V:ℝ) +
    (704/5)*(G.subtourLP-Fintype.card V)/3 - 2*(415/2+704/5+2*24)/3+(2/3)*a
  two : (G.tsp:ℝ) ≤ (Fintype.card V:ℝ) + ((Fintype.card V:ℝ)-2)*(1-2816/9041)/3 +
     (2816/9041)*(G.subtourLP-2)/2 +
      2*(415/2)/(9041/20)*(G.subtourLP-Fintype.card V) + H/(9041/20)

theorem discharge {G : Graph V E} {x₀ x : E → ℝ} (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ) (hpos : ∀ e, 0 < x₀ e)
    (ho : edgeSum x₀ Finset.univ = G.subtourLP)
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hdom : ∀ e, min (x₀ e) 1 ≤ x e) (C : Accounting G x₀ x) : Good G := by
  have hn := hc.1
  have h := direct_rank C.d hs hext hpos hx hcap hdom hn C.priority
    C.S C.T C.dis C.active C.source C.target
  rw [ho] at h
  have ht := PairTransfer.transfer C.pairs C.cost C.base C.weight C.extra C.refund
    C.local_bound C.incidence
  have hw : C.W ≤ 415/2 - 4 + 1276/5*(G.subtourLP-Fintype.card V) - 12*allOverage C.d x +
      4*C.d.backEdges.card + 2*((C.S.card:ℝ)+C.T.card) - (2/27)*C.H := by
    linarith only [ht,C.weights,C.counted,C.roles]
  have hid : (C.d.backEdges.card:ℝ) + Fintype.card V = (Fintype.card E : ℝ) + 1 := by
    exact_mod_cast back_edges_card_identity C.d
  have hb : (C.d.backEdges.card:ℝ) = (Fintype.card E:ℝ)-Fintype.card V+1 := by linarith only [hid]
  rw [hb] at h hw
  have hthree := PairTransfer.block h hw C.restore C.three
  have htwo := PairTransfer.signed C.two
  have hfinal := PairTransfer.combined (over_nonneg C.d x) hthree htwo
  obtain ⟨c,htour,hlen⟩ := tsp_attained G hc.2.1
  refine ⟨c,htour,?_⟩
  rw [hlen,saving,if_neg (show Fintype.card V ≠ 2 by omega)]
  linarith only [hfinal]

/-- Open. It suffices to construct the data on non-cycle positive extreme
    blocks. Sparse support, a dominating cap and the 3(n-1)/2 upper bound
    on the LP are given to the constructor, not requested from it. -/
def AnalyticInput : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Graph V E), G.IsSimple → IsTwoVertexConnected G →
      (¬ ∀ v, G.intDegree Finset.univ v = 2) →
      ∀ x₀ x : E → ℝ, x₀ ∈ G.subtourPolytope.extremePoints ℝ → (∀ e, 0 < x₀ e) →
        edgeSum x₀ Finset.univ = G.subtourLP → G.SubtourFeasible x →
        (∀ e, 0 < x e ∧ x e ≤ 1) → edgeSum x Finset.univ = G.subtourLP →
        (∀ e, min (x₀ e) 1 ≤ x e) →
        (Fintype.card E:ℝ) + G.subtourLP + 3 ≤ 3*(Fintype.card V:ℝ) →
        2*G.subtourLP + 3 ≤ 3*(Fintype.card V:ℝ) → Nonempty (Accounting G x₀ x)

theorem reduce_blocks (h : AnalyticInput) : PositiveBlocks := by
  intro V E _ _ _ _ G hs hc x₀ hext hpos ho
  by_cases hd : ∀ v, G.intDegree Finset.univ v = 2
  · exact cycle G hc.2.1 hc.1 hd
  obtain ⟨x,hx,hbox,hopt,hdom,_⟩ := dominating_capped_sparse_optimum G hs hc hext hpos ho
  have hsp := sparse_positive hs hext hpos hc.1
  rw [ho] at hsp
  have hle : G.subtourLP ≤ (Fintype.card E:ℝ) := by
    rw [← hopt]
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => (hbox e).2)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,edgeSum] using hh
  obtain ⟨C⟩ := h V E G hs hc hd x₀ x hext hpos ho hx hbox hopt hdom hsp (by linarith)
  exact discharge hs hc hext hpos ho hx (fun e => (hbox e).2) hdom C

end TSP.Charged
namespace TSP.MathlibInterface
open Charged
variable {V : Type} [Fintype V] [DecidableEq V]

theorem affine_of_input (h : AnalyticInput) (G : SimpleGraph V) (hc : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    ∃ c : Edge G → ℕ, IsTour G c ∧ 301069*(tourLength G c:ℝ) ≤
      417196*subtourLP G - 16*(subtourLP G - Fintype.card V) - 234414 := by
  obtain ⟨c,ht,hlen⟩ := AffineReduction.connected (reduce_blocks h) (labelledGraph G)
    (labelledGraph_simple G) ((labelledGraph_connected G).mpr hc) (by omega)
  refine ⟨c,(isTour_iff G c).mpr ht,?_⟩
  rw [tourLength_eq,subtourLP_eq]
  rw [AffineReduction.saving,if_neg (show Fintype.card V ≠ 2 by omega)] at hlen
  linarith only [hlen]

theorem ratio_of_input (h : AnalyticInput) (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) : (tsp G:ℝ) / subtourLP G ≤ 417196/301069 := by
  obtain ⟨c,ht,hlen⟩ := AffineReduction.connected (reduce_blocks h) (labelledGraph G)
    (labelledGraph_simple G) ((labelledGraph_connected G).mpr hc) hn
  have hlen' : (tourLength G c:ℝ) ≤ 417196/301069 * subtourLP G := by
    rw [tourLength_eq]
    rw [← subtourLP_eq] at hlen
    have hs : 0 ≤ AffineReduction.saving (Fintype.card V) := by
      unfold AffineReduction.saving; split <;> norm_num
    linarith only [hs,hlen,subtourLP_ge_card G hc hn]
  exact (div_le_iff₀ (subtourLP_pos G hc hn)).mpr
    ((Nat.cast_le.mpr (tsp_le_tour G ((isTour_iff G c).mpr ht))).trans hlen')

#print axioms TSP.AffineReduction.connected
#print axioms TSP.Charged.discharge
#print axioms TSP.Charged.reduce_blocks
#print axioms affine_of_input
#print axioms ratio_of_input
end TSP.MathlibInterface
