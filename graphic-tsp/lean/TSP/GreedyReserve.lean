import TSP.GreedyAllowance
namespace TSP.Charged
open Improvements20261105 ScoredParameters
set_option maxHeartbeats 5000000

theorem greedy_easy {t : ℕ} {q g b I : ℝ} (hq : 0 ≤ q) (hg : 0 ≤ g)
    (hsg : q+g ≤ 161/500) (hl : q ≤ 29/125)
    (hm : Mix t (2-q-g) q q b I) :
    19*I ≤ 96*(100/57)*(2-q-g)-132 := by
  obtain ⟨R,S,⟨⟨i,_,hi⟩,_⟩,⟨⟨j,_,hj⟩,_⟩,hI⟩ := hm
  have hr := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) i)
  have hs := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) j)
  have hR : R ≤ 0 := by linarith only [hi,hr,min_le_right (2-q-g) (i*q),Nat.cast_nonneg (α:=ℝ) i]
  have hS : S ≤ 0 := by linarith only [hj,hs,min_le_right (2-q-g) (j*q),Nat.cast_nonneg (α:=ℝ) j]
  unfold massSlope at hI
  rcases le_max_iff.mp hI with h|h
  · linarith only [h,hR,min_le_right ((t:ℝ)-1) R,hsg]
  · linarith only [h,hS,min_le_right ((t:ℝ)-1) (S-(1-2*(9/20))),min_le_right ((t:ℝ)-1) (100/57*(2-q-g)-1)]

theorem greedy_far {t : ℕ} {q g b I : ℝ} (hq : 0 ≤ q) (hg : 0 ≤ g)
    (hsg : q+g ≤ 161/500) (hm : Mix t (2-q-g) q q b I) (hq2 : 1/5 ≤ q) : I ≤ 28 := by
  obtain ⟨R,S,⟨⟨i,_,hi⟩,_⟩,⟨⟨j,_,hj⟩,_⟩,hI⟩ := hm
  have hl : q ≤ 161/500 := by linarith
  have hr := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) i)
  have hs := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) j)
  have hR : R ≤ 92/100 := by
    linarith only [hi,hr,min_le_right (2-q-g) (i*q),min_le_left (2-q-g) (i*q),hq2,hg]
  have hS : S ≤ 92/100 := by
    linarith only [hj,hs,min_le_right (2-q-g) (j*q),min_le_left (2-q-g) (j*q),hq2,hg]
  unfold massSlope at hI
  rcases le_max_iff.mp hI with h|h
  · linarith only [h,hR,min_le_right ((t:ℝ)-1) R]
  · linarith only [h,hS,min_le_right ((t:ℝ)-1) (S-(1-2*(9/20))),min_le_right ((t:ℝ)-1) (100/57*(2-q-g)-1),hq2,hg]

theorem chosen_greedy (t : ℕ) (q s g H I b : ℝ) (ht : 6 ≤ t)
    (hq : 0 ≤ q) (hqs : q ≤ s) (hg : 0 ≤ g) (hsg : s+g ≤ 161/500)
    (hb : 0 ≤ b) (hp : 2-q-g ≤ t*q)
    (hc : t ≤ 25 → q ≤ lower t ∨ upper t ≤ q ∨ incomingThreshold t ≤ g)
    (hm : Mix t (2-q-g) q q b I)
    (hH : 4*((t:ℝ)+1)+2*b-(560/519)*(667/10-415/2*(s+g))-24*(1-q)-I+162/19-1/100 ≤ H) :
    Reserve s g q H := by
  have hqg : q+g ≤ 161/500 := by linarith
  by_cases hbroad : 18 ≤ t ∧ 1/5 ≤ q
  · have hl : (18:ℝ) ≤ t := by exact_mod_cast hbroad.1
    have hu := greedy_far hq hg hqg hm hbroad.2
    have hv := hbroad.2
    refine ⟨Or.inl ⟨by linarith,by linarith⟩,fun hq9 => by linarith⟩
  rcases le_or_gt t 25 with ht25|ht26
  · rcases greedy_gate t q g ht ht25 hqg hg hp (hc ht25) with h|hh|hinc
    · exact (hbroad h).elim
    · have hl : q ≤ 29/125 := by by_contra! h; exact hbroad ⟨by omega,by linarith⟩
      exact greedy_tail t q s g H I b hq hqs hg hsg hb hp (Or.inr hh)
        (greedy_easy hq hg hqg hl hm) hH
    · have h9 : 9/100 ≤ g := by unfold incomingThreshold at hinc; split at hinc <;> linarith
      exact greedy_low t q s g H I b ht ht25 hq hqs hg hsg hb hp hinc
        (greedy_easy hq hg hqg (by linarith) hm) hH
  · have hl : q ≤ 29/125 := by by_contra! h; exact hbroad ⟨by omega,by linarith⟩
    exact greedy_tail t q s g H I b hq hqs hg hsg hb hp (Or.inl ht26)
      (greedy_easy hq hg hqg hl hm) hH
end TSP.Charged
