import TSP.Target
namespace TSP.Charged
open Improvements20261105 ScoredParameters
set_option maxHeartbeats 9000000

theorem reserve_target {q o e H y u N J c : ℝ} {r : ℕ}
    (hs : 0 ≤ q+o) (hg : 0 ≤ 1-q-e) (hsg : q+o+(1-q-e) ≤ 161/500)
    (hr : 2 ≤ r) (hr' : r ≤ 15) (hy : 0 ≤ y) (hu : 0 ≤ u) (hyn : y ≤ N) (hN : N ≤ 1)
    (hp : Pack r (2-(q+o)-y) N y c) (ht : targetRule r q y u N)
    (hm : Mix r (2-(q+o)-y) N y c J)
    (h : 3 ≤ r → Reserve (q+o) (1-q-e) q H) (hH : 0 ≤ H) :
    rowTarget q o e y u (2-(q+o)-y) J 1 r ≤ H + 4*((r:ℝ)-1)+2*c := by
  have hc := hp.1
  have hpack := hp.2.2.1
  have hforce : forceLoss y ≤ 8 := by
    unfold forceLoss
    exact max_le (by linarith [min_le_left y (1-y),min_le_right y (1-y)]) (by norm_num)
  rw [rowTarget,if_neg (show ¬((1:ℤ)=0 ∨ r=1) by omega)]
  refine le_trans (min_le_right _ _) ?_
  split
  case isFalse ha =>
    have hJ := cost_low hm (le_of_not_gt ha)
    have hgr := gain_aux (q:=q) (o:=o) (e:=e) (y:=y) (d:=48*y) rfl (by linarith)
    have hrr : (2:ℝ) ≤ r := by exact_mod_cast hr
    linarith only [hJ,hgr,hforce,hsg,ha,hrr,hH,hc,hg]
  rename_i ha
  have hcost := cost_cases hm ha (by linarith) (hy.trans hyn)
  have hG := gain_zero q o e y (2-(q+o)-y) 0
  let B := max (min (min y (1-y)) ((2-(q+o)-y)/2)) (min ((2-(q+o)-y)/2) u)
  have hb : min y (1-y) ≤ B :=
    le_trans (le_min le_rfl (by linarith [min_le_left y (1-y),min_le_right y (1-y)])) (le_max_left _ _)
  change 24*(2-(q+o)-y-1)+J-(24*B+_) ≤ _
  by_cases h2 : r=2
  · subst r
    have hn : N = y := ht.resolve_right (fun h => by have := h.1.1; omega)
    have hJ := cost_two hm
    rw [hn] at hpack
    push_cast at hpack ⊢
    rw [min_eq_right (by linarith : 1-y ≤ y)] at hb
    have hgr := gain_aux (q:=q) (o:=o) (e:=e) (y:=y) (d:=0) rfl (by linarith)
    unfold forceLoss at hgr
    rcases max_choice (24*min y (1-y)-4) (0:ℝ) with he|he
    all_goals rw [he] at hgr
    all_goals linarith only [hgr,min_le_right y (1-y),hJ,hpack,hsg,hH,hc,hb,hs,hg]
  have hr3 : 3 ≤ r := by omega
  have hres := h hr3
  obtain ⟨hwide,hgH⟩ := hres.broad hg hsg
  rcases ht with hn|⟨⟨hr4,_,hinc,hlo,hhi⟩,hbm⟩
  · subst N
    rcases le_or_gt y (1/2) with hhalf|hhalf
    · rw [min_eq_left (by linarith : y ≤ 1-y)] at hb
      have hsmall : 367/2*y-627/10-704/5*(1-q-e) ≤ savingTerm q o e y (2-(q+o)-y) 0 := by
        rcases le_or_gt (13/40) y with hyb|hyb
        · have hu' : forceLoss y ≤ 24*y-4 := by
            unfold forceLoss
            exact max_le (by linarith [min_le_left y (1-y)]) (by linarith)
          linarith only [gain_aux (q:=q) (o:=o) (e:=e) (y:=y) (d:=0) rfl hyb,hu']
        · linarith only [hyb,hG,hg]
      rcases hres.1 with hst|hh
      · linarith only [greedy_Strong hr3 hs hg hsg hy hhalf hc hG hsmall hcost hpack hst,hb]
      · linarith only [greedy_High hr3 hs hg hsg hy hhalf hc hG hsmall hcost hpack hh,hb]
    · rw [min_eq_right (by linarith : 1-y ≤ y)] at hb
      have hgr := gain_aux (q:=q) (o:=o) (e:=e) (y:=y) (d:=0) rfl (by linarith)
      have hl : 415/2*y-747/10-704/5*(1-q-e) ≤ savingTerm q o e y (2-(q+o)-y) 0 := by
        linarith only [hgr,hforce]
      linarith only [big_tree hr3 hs hg hhalf.le hc hl hcost hgH,hb]
  · have h8 : r ≤ 8 → 30-50*(q+o) ≤ H := by
      intro hle
      rw [incomingThreshold,if_pos hle] at hinc
      exact hres.2 hinc
    have hsc := scored_cap hr4 hr' hs (by linarith) hy hyn hc hpack hhi hlo hbm
      (show B = _ from rfl) ha hcost hwide h8
    linarith only [hsc,hG]
end TSP.Charged
