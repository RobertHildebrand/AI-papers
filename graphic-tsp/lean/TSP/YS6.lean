import TSP.TargetCuts
namespace TSP.Charged
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false

theorem score_6 {s y N J c B H : ℝ} {r : ℕ}
    (hr : 6 ≤ r) (hs : 0 ≤ s) (hs' : s ≤ 161/500)
    (hy : 0 ≤ y) (hy' : y ≤ N) (hc : 0 ≤ c) (hb : y ≤ B)
    (hN : N ≤ 407/1000) 
    (hB : N ≤ y+(57/100)*B ∨ N ≤ s ∧ 2-s-y ≤ 2*B)
    (hcost : Costs r (2-s-y) N y c J)
    (h : 30-50*s ≤ H) :
    24*(2-s-y-1)+J-24*B ≤ H + 4*((r:ℝ)-1) + 2*c := by
  have hr' : (6:ℝ) ≤ r := by exact_mod_cast hr
  rcases hcost with ⟨R,hR,hJ⟩|⟨R,hR,hJ⟩
  all_goals
    rcases hR with h0R|h3R|⟨hr4,h4a,h4b,h4c⟩|⟨n,hn,hn',hnr,hna,hnb⟩
    · rcases hB with hB|⟨hB,hBa⟩ <;> linarith
    · rcases hB with hB|⟨hB,hBa⟩ <;> linarith
    · rcases hB with hB|⟨hB,hBa⟩ <;> linarith
    · have hnr' : (n:ℝ) ≤ r := by exact_mod_cast hnr
      interval_cases n <;> push_cast at hna hnb hnr' <;> rcases hB with hB|⟨hB,hBa⟩ <;> linarith

end TSP.Charged
