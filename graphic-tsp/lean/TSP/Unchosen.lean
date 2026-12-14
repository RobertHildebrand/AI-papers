import TSP.Reserves
namespace TSP.Charged
set_option maxHeartbeats 16000000

theorem unchosen (t : ℕ) (q s g H : ℝ) (ht : 6 ≤ t)
    (hq : 0 ≤ q) (hqs : q ≤ s) (hg : 0 ≤ g) (hsg : s+g ≤ 161/500)
    (hpack : 2-q-g ≤ t*s)
    (hp : t ≤ 8 → 2-q-g ≤ t*(q+57/100*(s-q)))
    (hp' : 9 ≤ t → 2-q-g ≤ t*(q+1/2*(s-q)))
    (hH : 4*((t:ℝ)+1) - (560/519)*(667/10-415/2*(s+g))-84*g-1/100 ≤ H) :
    Reserve s g q H := by
  rcases le_or_gt 26 t with h26|h26
  · have ht' : (26:ℝ) ≤ t := by exact_mod_cast h26
    refine ⟨Or.inl ⟨?_,?_⟩,?_⟩ <;> (try intro hq9) <;> linarith
  have ht' : t ≤ 25 := by omega
  constructor
  · left
    constructor <;> interval_cases t <;> push_cast at hpack hH <;> linarith only [hpack,hH,hqs,hsg,hg]
  intro hq'
  rcases le_or_gt t 8 with ht8|ht8
  · specialize hp ht8
    interval_cases t <;> push_cast at hp hH <;> linarith only [hp,hH,hq',hg,hsg]
  · specialize hp' ht8
    interval_cases t <;> push_cast at hp' hH <;> linarith only [hp',hH,hq',hg,hsg]
end TSP.Charged
