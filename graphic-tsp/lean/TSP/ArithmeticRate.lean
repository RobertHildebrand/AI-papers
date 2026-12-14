import TSP.GSTPayments
import TSP.BoxRows

namespace TSP.Improvements20261105
open TSP.Charged
theorem roles_of_boxes (h : BoxRows 0) : RoleEstimate :=
  exact_roles (local_of_arithmetic all_general_pair_payments 0 le_rfl
    (arithmetic_of_small le_rfl (small_of_boxes h)))
theorem relaxed_of_boxes (h : BoxRows (1/60)) : RelaxedEstimate :=
  relaxed_roles (local_of_arithmetic all_general_pair_payments (1/60) (by norm_num)
    (arithmetic_of_small (by norm_num) (small_of_boxes h)))
end TSP.Improvements20261105

namespace TSP.MathlibInterface
open Charged Improvements20261105
variable {V : Type} [Fintype V] [DecidableEq V]
theorem sharp_of_boxes (h : BoxRows 0) (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    72629*(tsp G:ℝ) ≤ 100643*subtourLP G - (if Fintype.card V = 2 then 56028 else 56547) ∧
    (tsp G:ℝ)/subtourLP G < 100643/72629 ∧ (100643:ℝ)/72629 < 589484/425401 ∧
    (589484:ℝ)/425401 < 14524/10481 :=
  sharp_of_roles (roles_of_boxes h) G hc hn

theorem robust_of_boxes (h : BoxRows (1/60)) (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    72629*(tsp G:ℝ) ≤ (100643+519/4*(1/60))*subtourLP G - (if Fintype.card V = 2 then 56028 else 56547) ∧
    (tsp G:ℝ)/subtourLP G < 8051613/5810320 ∧ (8051613:ℝ)/5810320 < 14524/10481 :=
  robust_of_residual (relaxed_of_boxes h) G hc hn
end TSP.MathlibInterface
