import TSP.PriceCuts
namespace TSP.Charged
open Improvements20261105 ScoredParameters
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false

theorem scored_10 (q s g H I b U : ℝ) (hq : 0 ≤ q) (hqs : q ≤ s) (hg : 0 ≤ g)
    (hsg : s+g ≤ 161/500) (hb : 0 ≤ b) (hu : U = q+(1/2)*(s-q))
    (hp : 2-q-g ≤ 10*U) (hr : Raw 10 (2-q-g) U I)
    (hpart : b < 1 → 1-g ≤ 5*U)
    (hH : 4*(10+1)+2*b-(560/519)*(667/10-415/2*(s+g))-24*(1-q)-I+162/19-1/100 ≤ H) :
    Reserve s g q H := by
  have hd : localMassSlope 10 / coefficient 10 = 10/3 := by norm_num [coefficient,localMassSlope,upper]
  obtain ⟨n,w,hn,hnt,hw,hwa,h1,h2,h3,_⟩ := prices hr hd (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith)
  clear hr hd
  subst U
  push_cast at h1 h2
  rcases lt_or_ge b 1 with hbb|hbb
  · specialize hpart hbb
    refine ⟨Or.inl ⟨?_,?_⟩,?_⟩
    all_goals try intro hq9
    all_goals interval_cases n <;> push_cast at h1 h2 h3 hw <;> linarith
  · clear hpart
    refine ⟨Or.inl ⟨?_,?_⟩,?_⟩
    all_goals try intro hq9
    all_goals interval_cases n <;> push_cast at h1 h2 h3 hw <;> linarith

end TSP.Charged
