import TSP.X6
import TSP.X7
import TSP.X8
import TSP.X9
import TSP.X10
import TSP.X11
import TSP.X16
import TSP.X21

namespace TSP.Charged
open Improvements20261105 ScoredParameters
set_option maxHeartbeats 5000000

theorem chosen_scored (t : ℕ) (q s g H I b U : ℝ) (ht : 6 ≤ t) (ht' : t ≤ 25)
    (hq : 0 ≤ q) (hqs : q ≤ s) (hg : 0 ≤ g) (hsg : s+g ≤ 161/500)
    (hb : 0 ≤ b) (hp : 2-q-g ≤ t*U)
    (hu : U = q+coefficient t*(s-q))
    (hr : Raw t (2-q-g) U I)
    (hpart : b < 1 → ∀ l : ℕ, t = 2*l → 1-g ≤ l*U)
    (hH : 4*((t:ℝ)+1)+2*b-(560/519)*(667/10-415/2*(s+g))-24*(1-q)-I+162/19-1/100 ≤ H) :
    Reserve s g q H := by
  by_cases h6 : t=6
  · subst t
    push_cast at hp hH
    exact scored_6 q s g H I b U hq hqs hg hsg hb (by simpa [coefficient] using hu) hp hr
      (fun h => by simpa using hpart h 3 rfl)
      hH
  by_cases h7 : t=7
  · subst t
    push_cast at hp hH
    exact scored_7 q s g H I b U hq hqs hg hsg hb (by simpa [coefficient] using hu) hp hr
      hH
  by_cases h8 : t=8
  · subst t
    push_cast at hp hH
    exact scored_8 q s g H I b U hq hqs hg hsg hb (by simpa [coefficient] using hu) hp hr
      hH
  by_cases h9 : t=9
  · subst t
    push_cast at hp hH
    exact scored_9 q s g H I b U hq hqs hg hsg hb (by simpa [coefficient] using hu) hp hr
      hH
  by_cases h10 : t=10
  · subst t
    push_cast at hp hH
    exact scored_10 q s g H I b U hq hqs hg hsg hb (by simpa [coefficient] using hu) hp hr
      (fun h => by simpa using hpart h 5 rfl)
      hH

  have hu' : U = q+1/2*(s-q) := by
    rw [hu,show coefficient t = 1/2 by unfold coefficient;split_ifs <;> first | omega | rfl]
  by_cases ht15 : t ≤ 15
  · exact scored_from_11 t q s g H I b U (by omega) ht15 hq hqs hg hsg hb hu' hp hr hH
  by_cases ht20 : t ≤ 20
  · exact scored_from_16 t q s g H I b U (by omega) ht20 hq hqs hg hsg hb hu' hp hr hH
  exact scored_from_21 t q s g H I b U (by omega) ht' hq hqs hg hsg hb hu' hp hr hH
end TSP.Charged
