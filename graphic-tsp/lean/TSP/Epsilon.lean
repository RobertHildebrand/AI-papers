import TSP.RankBlocks
import TSP.BalancedExcess

namespace TSP.MathlibInterface
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The rank estimate with GST's original payments, on arbitrary connected graphs. -/
theorem rank_excess_bound (G : SimpleGraph V) (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    10481*(tsp G:ℝ) ≤ 14524*subtourLP G - 80*(subtourLP G - Fintype.card V) - 8166 := by
  obtain ⟨c,ht,h⟩ := ExcessGlue.connected Charged.rank_blocks (labelledGraph G)
    (labelledGraph_simple G) ((labelledGraph_connected G).mpr hc) (by omega)
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (tsp_le_tour G ((isTour_iff G c).mpr ht))
  rw [tourLength_eq] at hl
  rw [← subtourLP_eq, ExcessGlue.saving, ite_eq_right (show Fintype.card V ≠ 2 by omega)] at h
  linarith only [hl,h]

theorem large_excess_bound (G : SimpleGraph V) (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    325476*(tsp G:ℝ) ≤ 452791*subtourLP G - 105230*(subtourLP G - Fintype.card V) - 258484 := by
  obtain ⟨c,ht,h⟩ := Surplus.connected Charged.surplus_blocks (labelledGraph G)
    (labelledGraph_simple G) ((labelledGraph_connected G).mpr hc) (by omega)
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (tsp_le_tour G ((isTour_iff G c).mpr ht))
  rw [tourLength_eq] at hl
  rw [← subtourLP_eq, Surplus.saving, ite_eq_right (show Fintype.card V ≠ 2 by omega)] at h
  linarith only [hl,h]

/-- Four bounds valid simultaneously. The excess condition concerns the optimum. -/
theorem epsilon_bound (G : SimpleGraph V) (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    (ε : ℝ) (he : 0 ≤ ε) (hL : (1+ε)*(Fintype.card V:ℝ) ≤ subtourLP G) :
    let s := ε/(1+ε)
    (tsp G:ℝ)/subtourLP G <
      min (100643/72629) (min ((14524-80*s)/10481)
        (min ((260-56*s)/187) ((452791-105230*s)/325476))) := by
  have hp := subtourLP_pos G hc (by omega)
  have hm : ε/(1+ε)*subtourLP G ≤ subtourLP G - Fintype.card V := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1+ε)]
    linarith only [hL]
  obtain ⟨c,ht,hb⟩ := balanced_tour G hc hn
  have hl : (tsp G:ℝ) ≤ (tourLength G c:ℝ) := by exact_mod_cast tsp_le_tour G ht
  refine lt_min (graphic_bound G hc (by omega)).2.1 (lt_min ?_ (lt_min ?_ ?_))
  · apply (div_lt_iff₀ hp).mpr
    linarith only [hm,rank_excess_bound G hc hn]
  · apply (div_lt_iff₀ hp).mpr
    linarith only [hm,hb,hl]
  · apply (div_lt_iff₀ hp).mpr
    linarith only [hm,large_excess_bound G hc hn]

theorem excess_four_thirds (G : SimpleGraph V) (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hL : (1+18823/86407)*(Fintype.card V:ℝ) ≤ subtourLP G) :
    (tsp G:ℝ)/subtourLP G < 4/3 := by
  apply (div_lt_iff₀ (subtourLP_pos G hc (by omega))).mpr
  linarith only [large_excess_bound G hc hn,hL]

theorem relative_gst_saving :
    1 - ((100643:ℝ)/72629)/(14524/10481) = 24313/1054863596 ∧
    1 - ((100643:ℝ)/72629)/(89/64) = 22829/6463981 := by norm_num
end TSP.MathlibInterface
