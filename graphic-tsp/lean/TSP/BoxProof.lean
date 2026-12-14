import TSP.Recv
import TSP.ScoreReserve
import TSP.GreedyReserve
import TSP.Unchosen

namespace TSP.Charged
open Improvements20261105 ScoredParameters
set_option maxHeartbeats 5000000

theorem source_allowance (t : ℕ) (q o e M I b : ℝ) (i : ℤ)
    (ht : 6 ≤ t) (hi : i=0 ∨ i=1) (hq : 0 ≤ q) (ho : 0 ≤ o)
    (he : e ≤ 1-q) (hpos : 0 < (415/2)*(e-o)-704/5)
    (hp : Pack t (1+e) M q b) (hr : SourceCase t q o e M I b i) :
    Reserve (q+o) (1-q-e) q (roomLeft 0 t q o e I b i - 1/100 + if i=1 then 162/19 else 0) := by
  have hb := hp.1
  have hq' : q ≤ q+o := by linarith
  have hg : 0 ≤ 1-q-e := by linarith
  have hsg : q+o+(1-q-e) ≤ 161/500 := by linarith only [hpos]
  have hx : 1+e = 2-q-(1-q-e) := by ring
  have hu : M ≤ q+coefficient t*o := by
    rcases hr with ⟨h,_,_⟩ | ⟨_,_,_,h,_⟩
    · exact h.le.trans (le_add_of_nonneg_right (mul_nonneg (coefficient_bounds t).1.le ho))
    · exact h
  have hp' := hp.2.2.1
  rw [hx] at hp'
  have hpack := hp'.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  unfold roomLeft
  rcases hi with h|h
  · subst i
    norm_num
    apply unchosen t q (q+o) (1-q-e) _ ht hq hq' hg hsg
    · exact hpack.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_of_le_one_left ho (coefficient_bounds t).2.le)) (Nat.cast_nonneg _))
    · intro _
      rw [add_sub_cancel_left]
      exact hpack.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (show coefficient t ≤ 57/100 by unfold coefficient; split_ifs <;> norm_num) ho))
          (Nat.cast_nonneg _))
    · intro ht9
      have hc : coefficient t = 1/2 := by unfold coefficient; split_ifs <;> first | omega | rfl
      rw [add_sub_cancel_left,← hc]
      exact hpack
    · linarith only [hb]
  · subst i
    norm_num
    rcases hr with ⟨hm,hc,hI⟩|⟨ht',_,_,_,hI⟩
    · subst M
      rw [hx] at hI
      exact chosen_greedy t q (q+o) (1-q-e) _ I b ht hq hq' hg hsg hb hp' hc hI (by linarith)
    · have hI' := hI rfl
      rw [hx] at hI'
      apply chosen_scored t q (q+o) (1-q-e) _ I b _ ht ht' hq hq' hg hsg hb hpack
        (by ring) hI'
      · intro hb' l hl
        have h := hp.2.2.2 hb' (by linarith) l hl
        linarith only [h,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) l)]
      · linarith

def BoxMargin : Prop :=
  ∀ (t : ℕ) (q o e M I b : ℝ) (i : ℤ),
    6 ≤ t → t ≤ 59 → (i=0 ∨ i=1) → 0 ≤ q → 0 ≤ o → e ≤ 1-q →
    0 < (415/2)*(e-o)-704/5 → q ≤ M → M ≤ 1 →
    Pack t (1+e) M q b → SourceCase t q o e M I b i →
    0 ≤ (roomLeft 0 t q o e I b i - 1/100) ∧
      ∀ (r : ℕ) (y u N J c : ℝ),
        2 ≤ r → r ≤ 15 → 0 ≤ y → 0 ≤ u → y ≤ N → N ≤ 1 →
        Pack r (2-(q+o)-y) N y c → targetRule r q y u N →
        Mix r (2-(q+o)-y) N y c J →
        rowTarget q o e y u (2-(q+o)-y) J 1 r ≤
          (roomLeft 0 t q o e I b i - 1/100) + (4+0)*((r:ℝ)-1) + 2*c +
            (162/19)*((if i=1 ∧ 3 ≤ r then 1 else 0 : ℕ) : ℝ)

theorem box_margin : BoxMargin := by
  intro t q o e M I b i ht _ hi hq ho he hpos _ _ hp hr
  have h := source_allowance t q o e M I b i ht hi hq ho he hpos hp hr
  have hg : 0 ≤ 1-q-e := by linarith
  have hsg : q+o+(1-q-e) ≤ 161/500 := by linarith only [hpos]
  have hbase : 0 ≤ roomLeft 0 t q o e I b i - 1/100 := by
    rcases h.1 with ⟨h1,_⟩|⟨h9,_,h1⟩ <;> split_ifs at h1 <;> linarith
  refine ⟨hbase,?_⟩
  intro r y u N J c hr2 hr15 hy hu hyn hn hpack htar hmix
  let H := roomLeft 0 t q o e I b i - 1/100 +
     (162/19)*((if i=1 ∧ 3 ≤ r then 1 else 0 : ℕ) : ℝ)
  have hres : 3 ≤ r → Reserve (q+o) (1-q-e) q H := by
    intro hr3
    unfold H
    simpa [hr3,apply_ite, mul_ite] using h
  have hpos' : 0 ≤ H := add_nonneg hbase (by positivity)
  have hk := reserve_target (by linarith : 0 ≤ q+o) hg hsg hr2 hr15 hy hu hyn hn hpack htar hmix hres hpos'
  unfold H at hk
  linarith only [hk]

theorem boxes : BoxRows 0 := by
  intro t q o e M I b i ht ht' hi hq ho he hpos h1 h2 hp hr
  obtain ⟨hroom,h⟩ := box_margin t q o e M I b i ht ht' hi hq ho he hpos h1 h2 hp hr
  refine ⟨by linarith,?_⟩
  intro r y u N J c hr2 hr15 hy hu hyn hn hpack htar hmix
  linarith only [h r y u N J c hr2 hr15 hy hu hyn hn hpack htar hmix]
end TSP.Charged
