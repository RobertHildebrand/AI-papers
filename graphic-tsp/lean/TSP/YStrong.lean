import TSP.TargetCuts
namespace TSP.Charged
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false

theorem greedy_Strong {s g y J c G H : ℝ} {r : ℕ}
    (hr : 3 ≤ r) (hs : 0 ≤ s) (hg : 0 ≤ g) (hsg : s+g ≤ 161/500)
    (hy : 0 ≤ y) (hy' : y ≤ 1/2) (hc : 0 ≤ c)
    (hG : 0 ≤ G) (hG' : (367/2)*y-627/10-(704/5)*g ≤ G)
    (hcost : Costs r (2-s-y) y y c J) (hp : 2-s-y ≤ r*y)
    (h : Strong s g H) :
    24*(2-s-y-1)+J-24*y-G ≤ H + 4*((r:ℝ)-1) + 2*c := by
  obtain ⟨h1,h2⟩ := h
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  rcases hcost with ⟨R,hR,hJ⟩|⟨R,hR,hJ⟩
  all_goals
    rcases hR with h0R|h3R|⟨hr4,h4a,h4b,h4c⟩|⟨n,hn,hn',hnr,hna,hnb⟩
    · rcases le_or_gt 7 r with hv|hv
      · have hv' : (7:ℝ) ≤ r := by exact_mod_cast hv
        linarith
      · interval_cases r <;> norm_num at hp ⊢ <;> linarith
    · rcases le_or_gt 5 r with hv|hv
      · have hv' : (5:ℝ) ≤ r := by exact_mod_cast hv
        linarith
      · interval_cases r <;> push_cast at hp ⊢ <;> linarith
    · have haux : (5:ℝ) ≤ r ∨ ((r:ℝ) = 4 ∧ 2-s-y ≤ 4*y) := by
        by_cases hf : r=4
        · subst r; push_cast at hp ⊢; exact Or.inr ⟨rfl,hp⟩
        exact Or.inl (by exact_mod_cast (show 5 ≤ r by omega))
      rcases lt_or_ge c 1 with hh|hh
      · specialize h4c rfl hh
        rcases haux with ht|⟨ht,ht'⟩ <;> linarith
      · rcases haux with ht|⟨ht,ht'⟩ <;> linarith
    · have hnr' : (n:ℝ) ≤ r := by exact_mod_cast hnr
      interval_cases n <;> push_cast at hna hnb hnr' <;> linarith

end TSP.Charged
