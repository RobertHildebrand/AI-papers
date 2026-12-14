import TSP.PriceCuts
namespace TSP.Charged
open Improvements20261105 ScoredParameters
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false

theorem scored_from_16 (t : ℕ) (q s g H I b U : ℝ) (ht : 16 ≤ t) (ht' : t ≤ 20)
    (hq : 0 ≤ q) (hqs : q ≤ s) (hg : 0 ≤ g)
    (hsg : s+g ≤ 161/500) (hb : 0 ≤ b) (hu : U = q+1/2*(s-q))
    (hp : 2-q-g ≤ t*U) (hr : Raw t (2-q-g) U I)
    (hH : 4*((t:ℝ)+1)+2*b-(560/519)*(667/10-415/2*(s+g))-24*(1-q)-I+162/19-1/100 ≤ H) :
    Reserve s g q H := by
  obtain ⟨h0,k,hk,h1,h2⟩ := wide_prices hr (by omega) (by linarith) (by linarith) (by linarith)
  clear hr
  subst U
  refine ⟨Or.inl ⟨?_,?_⟩,?_⟩
  all_goals try intro hq9
  all_goals rcases hk with hh|hh <;> rw [hh] at h1 h2 <;> interval_cases t <;> push_cast at h1 h2 h0 hH hp <;> linarith

end TSP.Charged
