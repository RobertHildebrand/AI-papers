import TSP.PriceCuts
namespace TSP.Charged
open Improvements20261105 ScoredParameters
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false

theorem scored_8 (q s g H I b U : ℝ) (hq : 0 ≤ q) (hqs : q ≤ s) (hg : 0 ≤ g)
    (hsg : s+g ≤ 161/500) (hb : 0 ≤ b) (hu : U = q+(57/100)*(s-q))
    (hp : 2-q-g ≤ 8*U) (hr : Raw 8 (2-q-g) U I)
    
    (hH : 4*(8+1)+2*b-(560/519)*(667/10-415/2*(s+g))-24*(1-q)-I+162/19-1/100 ≤ H) :
    Reserve s g q H := by
  have hd : localMassSlope 8 / coefficient 8 = 12500/4674 := by norm_num [coefficient,localMassSlope,upper]
  obtain ⟨n,w,hn,hnt,hw,hwa,h1,h2,h3,_⟩ := prices hr hd (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith)
  clear hr hd
  subst U
  push_cast at h1 h2
  
  
  refine ⟨Or.inl ⟨?_,?_⟩,?_⟩
  all_goals try intro hq9
  all_goals interval_cases n <;> push_cast at h1 h2 h3 hw <;> linarith

end TSP.Charged
