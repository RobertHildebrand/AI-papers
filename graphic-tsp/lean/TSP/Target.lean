import TSP.YS4
import TSP.YS5
import TSP.YS6
import TSP.YS9
import TSP.YHigh
import TSP.YStrong
namespace TSP.Charged
open Improvements20261105 ScoredParameters
set_option maxHeartbeats 8000000

theorem big_tree {r : ℕ} {s g y J c G H : ℝ} (hr : 3 ≤ r)
    (hs : 0 ≤ s) (hg : 0 ≤ g) (hy : 1/2 ≤ y) (hc : 0 ≤ c)
    (hG : 415/2*y-747/10-704/5*g ≤ G)
    (hcost : Costs r (2-s-y) y y c J) (h : 141*g ≤ H) :
    24*(2-s-y-1)+J-24*(1-y)-G ≤ H+4*((r:ℝ)-1)+2*c := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  rcases hcost with ⟨R,hR,hJ⟩|⟨R,hR,hJ⟩
  all_goals
    rcases hR with h0R|h3R|⟨hr4,h4a,h4b,h4c⟩|⟨n,hn,hn',hnr,hna,hnb⟩
    · linarith
    · linarith
    · linarith
    · have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
      linarith

theorem gain_aux {q o e y a d : ℝ} (ha : a=2-(q+o)-y) (hy : 13/40 ≤ y) :
    (415/2)*y-667/10-(704/5)*(1-q-e)-forceLoss y-d ≤ savingTerm q o e y a d := by
  rw [savingTerm, if_pos hy,ha]
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  linarith

theorem gain_zero (q o e y a d : ℝ) : 0 ≤ savingTerm q o e y a d := by
  unfold savingTerm
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem scored_cap {r : ℕ} {s y u N c B J H : ℝ}
    (hr : 4 ≤ r) (hr' : r ≤ 15)
    (hs : 0 ≤ s) (hs' : s ≤ 161/500) (hy : 0 ≤ y) (hyn : y ≤ N)
    (hc : 0 ≤ c) (hpack : 2-s-y ≤ r*N)
    (hN : N ≤ upper r) (hlo : lower r ≤ N)
    (hm : N ≤ benchmark r N y u)
    (hB : B = max (min (min y (1-y)) ((2-s-y)/2)) (min ((2-s-y)/2) u))
    (ha : 1 < 2-s-y)
    (hcost : Costs r (2-s-y) N y c J)
    (h : 27/2-30*s ≤ H) (h8 : r ≤ 8 → 30-50*s ≤ H) :
    24*(2-s-y-1)+J-24*B ≤ H+4*((r:ℝ)-1)+2*c := by
  have hyh := hN.trans (upper_bounds r).2
  have hb : y ≤ B := by
    rw [hB]
    exact le_trans (le_min (le_min le_rfl (by linarith)) (by linarith)) (le_max_left _ _)
  have hbc (k : ℝ) (hk : coefficient r ≤ k) : N ≤ y+k*B ∨ N ≤ s ∧ 2-s-y ≤ 2*B := by
    have hh : min ((2-s-y)/2) u ≤ B := by rw [hB];exact le_max_right _ _
    rcases le_total u ((2-s-y)/2) with h1|h1
    · rw [min_eq_right h1] at hh
      exact Or.inl ((hm.trans benchmark_le_uncapped).trans (add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left hh (coefficient_bounds _).1.le).trans
          (mul_le_mul_of_nonneg_right hk (hy.trans hb)))))
    rw [min_eq_left h1] at hh
    by_cases h2 : 1-N ≤ B
    · exact Or.inl ((hm.trans benchmark_le_cap).trans (add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left h2 (coefficient_bounds _).1.le).trans
          (mul_le_mul_of_nonneg_right hk (hy.trans hb)))))
    exact Or.inr ⟨by linarith,by linarith⟩
  by_cases h4 : r=4
  · subst r
    push_cast at hpack
    exact score_4 le_rfl hs hs' hy hyn hc hb (by simpa [upper] using hN)
      (by simpa [lower] using hlo) hpack (hbc _ (by norm_num [coefficient])) hcost (h8 (by decide))
  by_cases h5 : r=5
  · subst r
    exact score_5 le_rfl hs hs' hy hyn hc hb (by simpa [upper] using hN)
      (hbc _ (by norm_num [coefficient])) hcost (h8 (by decide))
  have hr6 : 6 ≤ r := by omega
  rcases le_or_gt r 8 with hle|hgt
  · exact score_6 hr6 hs hs' hy hyn hc hb
      (hN.trans (by interval_cases r <;> norm_num [upper]))
      (hbc _ (by unfold coefficient;split_ifs <;> norm_num)) hcost (h8 hle)
  have hr9 : 9 ≤ r := hgt
  exact score_9 hr9 hs hs' hy hyn hc hb
    (hN.trans (by unfold upper;split_ifs <;> first | omega | norm_num))
    (hbc _ (by unfold coefficient;split_ifs <;> first | omega | norm_num)) hcost h
end TSP.Charged
