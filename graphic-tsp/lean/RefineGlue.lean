import TSP.GraphicBound
import TSP.SupportExtreme
import TSP.ArticulationLP

namespace TSP.WeightedGlue
open Graph Chapter06 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

noncomputable def small (t : ℝ) : ℝ := if 0 < t then max (1-20000*t) 0 else 0

noncomputable def loss (x : E → ℝ) := edgeSum (fun e => small (x e)) univ

theorem loss_nonneg (x : E → ℝ) : 0 ≤ loss x := by
  apply sum_nonneg
  intro i _
  unfold small
  split <;> positivity

theorem loss_add (G : Graph V E) (hs : G.IsSimple) (x : E → ℝ) (A : Finset V)
    (r : V) (hA : G.AttachedAt A r) :
    loss (restrictEdgeVector (G.insideEdges A) x) +
    loss (restrictEdgeVector (G.insideEdges (otherPiece A r)) x) = loss x :=
  piece_objectives_add G hs A r hA (fun e => small (x e))

theorem loss_support (x : E → ℝ) :
    loss (restrictEdgeVector (positiveSupport x) x) = loss x := by
  change edgeSum (restrictEdgeVector (positiveSupport x) (fun e => small (x e))) univ = _
  rw [restrictEdgeVector_edgeSum, includeEdges_univ]
  apply sum_subset (subset_univ _)
  intro e _ he
  exact ite_eq_right (show ¬ 0 < x e from fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩))

noncomputable def saving (n : ℕ) : ℝ := if n = 2 then 29900156154 else 30177094554
def Good (G : Graph V E) (x : E → ℝ) : Prop :=
  ∃ c : E → ℕ, G.IsTour c ∧
    38759526679 * (tourLength c : ℝ) ≤ 53709604756*G.subtourLP -
      saving (Fintype.card V) - 1461504*(G.subtourLP - Fintype.card V) + 346173*loss x

theorem bridge (G : Graph V E) (x : E → ℝ) (hs : G.IsSimple) (hc : G.Connected)
    (hn : Fintype.card V = 2) : Good G x := by
  refine ⟨fun _ => 2, doubledGraph_isTour G hc, ?_⟩
  have hcard := simple_edge_card_le_one G hs hn.le
  have hlen : (tourLength (fun _ : E => 2) : ℝ) ≤ 2 := by
    simp only [tourLength, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_left (by norm_num) (by exact_mod_cast hcard)
  have hlp := subtourLP_ge_card G hc hn.ge
  rw [hn] at hlp ⊢
  norm_num [saving] at hlp ⊢
  linarith [loss_nonneg x]

theorem cycle (G : Graph V E) (x : E → ℝ) (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hd : ∀ v, G.intDegree Finset.univ v = 2) : Good G x := by
  obtain ⟨ht, he⟩ := degree_two_unit_tour G hc hd
  refine ⟨_,ht,?_⟩
  rw [he,saving,ite_eq_right (show Fintype.card V ≠ 2 by omega)]
  have hn' : (3:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  linarith [loss_nonneg x,subtourLP_ge_card G hc (by omega)]

theorem attach (G : Graph V E) (x : E → ℝ) (hs : G.IsSimple) (hc : G.Connected)
    (A : Finset V) (r : V) (hA : G.AttachedAt A r)
    (hl : Good (G.inducedSubgraph A) (restrictEdgeVector (G.insideEdges A) x))
    (hr : Good (G.inducedSubgraph (otherPiece A r)) (restrictEdgeVector (G.insideEdges (otherPiece A r)) x)) : Good G x := by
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
  have hlo (n : ℕ) : (29900156154 : ℝ) ≤ saving n := by unfold saving; split <;> norm_num
  have hup (n : ℕ) : saving n ≤ (30177094554 : ℝ) := by unfold saving; split <;> norm_num
  linarith only [hlo A.card,hlo (otherPiece A r).card,hup (Fintype.card V),hreal,hlen,hlen',hlp,loss_add G hs x A r hA]

def PositiveBlocks : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Graph V E), G.IsSimple → IsTwoVertexConnected G →
      ∀ x : E → ℝ, x ∈ G.subtourPolytope.extremePoints ℝ → (∀ e, 0 < x e) →
        edgeSum x Finset.univ = G.subtourLP → Good G x

theorem connected (hb : PositiveBlocks) (G : Graph V E) (hs : G.IsSimple)
    (hc : G.Connected) (hn : 2 ≤ Fintype.card V) (x : E → ℝ)
    (hx : x ∈ G.subtourPolytope.extremePoints ℝ) (ho : edgeSum x univ = G.subtourLP) : Good G x := by
  have claim : ∀ n : ℕ, ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Graph V E), Fintype.card V + Fintype.card E = n → G.IsSimple → G.Connected →
      2 ≤ Fintype.card V → ∀ x : E → ℝ, x ∈ G.subtourPolytope.extremePoints ℝ →
      edgeSum x univ = G.subtourLP → Good G x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E _ _ _ _ G hn hs hc hsize x hx ho
      by_cases hsmall : Fintype.card V ≤ 2
      · exact bridge G x hs hc (by omega)
      · by_cases hp : ∀ e, 0 < x e
        · by_cases htwo : IsTwoVertexConnected G
          · exact hb V E G hs htwo x hx hp ho
          · obtain ⟨r, A, hA, hsizeA, hltA, hsizeB, hltB⟩ :=
              exists_articulation_split G hc (by omega) htwo
            have heA : (G.insideEdges A).card ≤ Fintype.card E := by
              simpa using Finset.card_le_card (Finset.subset_univ (G.insideEdges A))
            have heB : (G.insideEdges (otherPiece A r)).card ≤ Fintype.card E := by
              simpa using Finset.card_le_card (Finset.subset_univ (G.insideEdges (otherPiece A r)))
            obtain ⟨⟨ha,oa⟩,hb,ob⟩ := articulation_optimal_extreme_restrictions G A r hA hx ho
            have hleft := ih (A.card + (G.insideEdges A).card) (by omega)
              A (G.insideEdges A) (G.inducedSubgraph A) (by simp)
              (induced_simple G hs A) (attached_connected G A r hA hx.1) (by simpa) _ ha oa
            have hright := ih ((otherPiece A r).card + (G.insideEdges (otherPiece A r)).card) (by omega)
              (otherPiece A r) (G.insideEdges (otherPiece A r)) (G.inducedSubgraph (otherPiece A r)) (by simp)
              (induced_simple G hs _) (attached_connected G _ r (otherPiece_attached G A r hA) hx.1) (by simpa) _ hb ob
            exact attach G x hs hc A r hA hleft hright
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
            (restrict_simple G hs _) hcon hsize _ (positiveSupport_extreme G hx)
            (by rw [positiveSupport_objective x hx.1.1,positiveSupport_optimal G hc hx.1 ho,ho])
          refine ⟨extendMultiplicity (positiveSupport x) c, extendMultiplicity_isTour G _ c hct, ?_⟩
          rw [extendMultiplicity_length]
          rwa [positiveSupport_optimal G hc hx.1 ho,loss_support] at hlen
  exact claim _ V E G rfl hs hc hn x hx ho

end TSP.WeightedGlue
