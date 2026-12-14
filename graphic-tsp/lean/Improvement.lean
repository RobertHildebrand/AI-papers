import RefineBound
namespace TSP.MathlibInterface
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Same input as GST general_tour_bound_of_cut_weights. In particular even the
one-vertex case is included, and no optimality of the LP vector is assumed. -/
theorem improved_tour_of_cut_weights (G : SimpleGraph V) (hc : G.Connected)
    (x : Edge G → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hcut : ∀ U : Finset V, U.Nonempty → Uᶜ.Nonempty → 2 ≤ ∑ e ∈ cutEdges G U, x e) :
    ∃ c : Edge G → ℕ, IsTour G c ∧
      (tourLength G c : ℝ) ≤ (100643 / 72629 : ℝ) * ∑ e, x e := by
  have hl : subtourLP G ≤ ∑ e, x e := subtourLP_le G ⟨hx,hcut⟩
  by_cases hn : 2 ≤ Fintype.card V
  · obtain ⟨c,hc',ht⟩ := tsp_attained G hc
    refine ⟨c,hc',?_⟩
    rw [ht]
    have hh := (graphic_bound G hc hn).1
    split at hh <;> linarith only [hh,hl]
  obtain ⟨c,ht,hlen⟩ := Graph.small_graph_tour_bound (labelledGraph G)
    (labelledGraph_simple G) ((labelledGraph_connected G).mpr hc) (by omega)
    (100643/72629) (by norm_num)
  refine ⟨c,(isTour_iff G c).mpr ht,?_⟩
  rw [tourLength_eq]
  rw [← subtourLP_eq] at hlen
  linarith only [hl,hlen]

theorem strict_general_improvement (G : SimpleGraph V) (hc : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    (tsp G:ℝ) ≤ (100643*subtourLP G-56547)/72629 ∧
    (100643*subtourLP G-56547)/72629 < (14524*subtourLP G-8086)/10481 ∧
    (14524:ℝ)/10481-100643/72629 = 24313/761224549 := by
  refine ⟨?_,?_,by norm_num⟩
  · linarith only [graphic_bound_three G hc hn]
  · linarith only [subtourLP_nonneg G hc]

/-- Comparison with the stronger saving used for a single positive block in GST. -/
theorem block_comparison (L : ℝ) :
    (100643*L-56547)/72629 < (14524*L-8166)/10481 ↔ 10227 < 593*L := by
  constructor <;> intro h <;> linarith only [h]

/-- Exact comparison, including both additive terms. -/
theorem weighted_comparison (L n Z : ℝ) :
    (53709604756*L - 30177094554 - 1461504*(L-n) + 346173*Z)/38759526679 <
    (100643*L - 56547)/72629 ↔
    25142198817*Z < 269361*(593*L-10227)+106147574016*(L-n) := by
  constructor <;> intro h <;> linarith only [h]

theorem weighted_certificate (G : SimpleGraph V) (hc : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    ∃ x : Edge G → ℝ, x ∈ {y | SubtourFeasible G y}.extremePoints ℝ ∧
      lpCost G x = subtourLP G ∧
      (tsp G:ℝ) ≤ min ((100643*subtourLP G - 56547)/72629)
        ((53709604756*subtourLP G - 30177094554 -
          1461504*(subtourLP G-Fintype.card V) + 346173*tinyCost G x)/38759526679) := by
  have hf : {y | SubtourFeasible G y} = (labelledGraph G).subtourPolytope := by
    ext y
    exact subtourFeasible_iff G y
  obtain ⟨x,hx,ho⟩ := Graph.exists_optimal_extreme_subtour (labelledGraph G)
    ((labelledGraph_connected G).mpr hc)
  rw [← hf] at hx
  rw [← lpCost_eq G,← subtourLP_eq G] at ho
  exact ⟨x,hx,ho,le_min (strict_general_improvement G hc hn).1
    (by linarith only [weighted_graphic_bound G hc hn x hx ho])⟩

/-- Concrete integer consequences at illustrative LP values. -/
theorem cutoff_checks :
    (390:ℝ) ≤ (14524*282-8166)/10481 ∧
    (100643*282-56547:ℝ)/72629 < 390 ∧
    (15346:ℝ) ≤ (100643*11075-56547)/72629 ∧
    (53709604756*11075-30177094554:ℝ)/38759526679 < 15346 := by norm_num

end TSP.MathlibInterface
