import TSP.Reserves
namespace TSP.Charged
open Improvements20261105 ScoredParameters
set_option maxHeartbeats 36000000

theorem greedy_gate (t : ℕ) (q g : ℝ) (ht : 6 ≤ t) (ht' : t ≤ 25)
    (hsg : q+g ≤ 161/500) (hg : 0 ≤ g) (hp : 2-q-g ≤ t*q)
    (hc : q ≤ lower t ∨ upper t ≤ q ∨ incomingThreshold t ≤ g) :
    (18 ≤ t ∧ 1/5 ≤ q) ∨ (24 ≤ t ∧ 7/100 ≤ g) ∨ incomingThreshold t ≤ g := by
  rcases hc with hl|hu|hi
  · right
    by_cases h : 24 ≤ t
    · left; refine ⟨h,?_⟩
      interval_cases t <;> norm_num [lower,min_def,max_def] at hl hp <;> linarith
    right
    have ht23 : t ≤ 23 := by omega
    interval_cases t <;> norm_num [lower,min_def,max_def,incomingThreshold] at hl hp ⊢ <;> linarith
  · left
    unfold upper at hu
    split_ifs at hu <;> constructor <;> first | omega | linarith
  · exact Or.inr (Or.inr hi)

theorem greedy_low (t : ℕ) (q s g H I b : ℝ) (ht : 6 ≤ t) (ht' : t ≤ 25)
    (hq : 0 ≤ q) (hqs : q ≤ s) (hg : 0 ≤ g) (hsg : s+g ≤ 161/500)
    (hb : 0 ≤ b) (hp : 2-q-g ≤ t*q) (hi : incomingThreshold t ≤ g)
    (hI : 19*I ≤ 96*(100/57)*(2-q-g)-132)
    (hH : 4*((t:ℝ)+1)+2*b-(560/519)*(667/10-415/2*(s+g))-24*(1-q)-I+162/19-1/100 ≤ H) :
    Reserve s g q H := by
  have h9 : 9/100 ≤ g := by unfold incomingThreshold at hi; split at hi <;> linarith
  refine ⟨Or.inr ⟨h9,?_,?_⟩,?_⟩
  all_goals try intro hq9
  all_goals interval_cases t <;> norm_num [incomingThreshold] at hH hi hp <;> linarith

theorem greedy_tail (t : ℕ) (q s g H I b : ℝ)
    (hq : 0 ≤ q) (hqs : q ≤ s) (hg : 0 ≤ g) (hsg : s+g ≤ 161/500)
    (hb : 0 ≤ b) (hp : 2-q-g ≤ t*q)
    (ht : 26 ≤ t ∨ 24 ≤ t ∧ 7/100 ≤ g)
    (hI : 19*I ≤ 96*(100/57)*(2-q-g)-132)
    (hH : 4*((t:ℝ)+1)+2*b-(560/519)*(667/10-415/2*(s+g))-24*(1-q)-I+162/19-1/100 ≤ H) :
    Reserve s g q H := by
  have hl : (24:ℝ) ≤ t := by exact_mod_cast (show 24 ≤ t by omega)
  rcases le_or_gt 33 t with h33|h33
  · have h33' : (33:ℝ) ≤ t := by exact_mod_cast h33
    exact ⟨Or.inl ⟨by linarith,by linarith⟩,fun _ => by linarith⟩
  have hu := hp.trans (mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ 32 by exact_mod_cast (show t ≤ 32 by omega)) hq)
  refine ⟨Or.inl ⟨by linarith,by linarith⟩,?_⟩
  intro hq9
  have ht24 : 24 ≤ t := by omega
  rcases ht with h|⟨h,h7⟩ <;> interval_cases t <;> push_cast at hH hp <;> linarith
end TSP.Charged
