import TSP.WholeMatching
import TSP.TourGluing
import TSP.SmallGraphs
import TSP.Cycle
import TSP.MathlibInterface.Optimization
import TSP.PairTransfer

/- Adapted from GST GeneralGluing. The new induction keeps both the
   term in |V| and the stronger constant when |V| > 2. -/
namespace TSP.RobustGlue
open Graph Chapter06 Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

noncomputable def saving (n : ℕ) : ℝ := if n = 2 then 56028 else 56547
def Good (G : Graph V E) : Prop :=
  ∃ c : E → ℕ, G.IsTour c ∧
    72629 * (tourLength c : ℝ) ≤ (100643+519/4*(1/60))*G.subtourLP + 0*(Fintype.card V : ℝ) - saving (Fintype.card V)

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
  have hlo (n : ℕ) : (56028 : ℝ) ≤ saving n := by unfold saving; split <;> norm_num
  have hup (n : ℕ) : saving n ≤ (56547 : ℝ) := by unfold saving; split <;> norm_num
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

end TSP.RobustGlue

namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset RobustGlue
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

def RelaxedEstimate : Prop :=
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
          residual d x₀ C (actualCost d C owner rootStar R m a) ≤ G.subtourLP / 60

theorem relaxed_blocks (h : RelaxedEstimate) : RobustGlue.PositiveBlocks := by
  intro V E _ _ _ dec
  letI ord : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  have eqdec : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst dec
  intro G hs hc x₀ hext hpos ho
  by_cases hd : ∀ v, G.intDegree univ v = 2
  · exact RobustGlue.cycle G hc.2.1 hc.1 hd
  obtain ⟨x,hx,hbox,hopt,hdom,_⟩ := dominating_capped_sparse_optimum G hs hc hext hpos ho
  obtain ⟨r,hrest⟩ := h V E G hs hc hd x₀ x hext hpos ho hx hbox hopt hdom
  let d := scoredDFS G x hs hc.2.1 r
  have hb := fun e => (hbox e).2
  have hp := scoredDFS_unit_priority G x hs hc.2.1 r hb
  have hn : 2 ≤ Fintype.card V := by have ht := hc.1; omega
  obtain ⟨z,pr,_⟩ := project_and_match d hs hx hb hdom hn hp
  obtain ⟨owner,hv⟩ := exists_validOwner d.stars d.dfs_removable_system.2.1
  obtain ⟨root,hr,_⟩ := root_star_exists d hc (twoVertexConnected_min_degree G hs hc _)
  obtain ⟨C,Y,R,Z,m,a,ha,_,hquant⟩ := quantitative d hs hc hext hpos ho hx hb hopt hdom hp pr owner hv root hr
  have hm := hrest z pr C owner root Y R Z m a hn hb hv hr ha
  obtain ⟨c,ht,hl⟩ := tsp_attained G hc.2.1
  refine ⟨c,ht,?_⟩
  rw [hl, RobustGlue.saving, if_neg (show Fintype.card V ≠ 2 by have h := hc.1; omega)]
  linarith only [hm,hquant]

end TSP.Charged

namespace TSP.MathlibInterface
open Charged
variable {V : Type} [Fintype V] [DecidableEq V]
theorem robust_of_residual (h : RelaxedEstimate) (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    72629*(tsp G:ℝ) ≤ (100643+519/4*(1/60))*subtourLP G - (if Fintype.card V = 2 then 56028 else 56547) ∧
    (tsp G:ℝ)/subtourLP G < 8051613/5810320 ∧ (8051613:ℝ)/5810320 < 14524/10481 := by
  obtain ⟨c,ht,hlen⟩ := RobustGlue.connected (relaxed_blocks h) (labelledGraph G)
    (labelledGraph_simple G) ((labelledGraph_connected G).mpr hc) hn
  have htsp := Nat.cast_le (α:=ℝ) |>.mpr (tsp_le_tour G ((isTour_iff G c).mpr ht))
  rw [tourLength_eq] at htsp
  rw [← subtourLP_eq] at hlen
  unfold RobustGlue.saving at hlen
  refine ⟨by linarith only [hlen,htsp], (div_lt_iff₀ (subtourLP_pos G hc hn)).mpr ?_, by norm_num⟩
  split at hlen <;> linarith only [hlen,htsp]

#print axioms robust_of_residual
end TSP.MathlibInterface
