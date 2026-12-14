import TSP.Scalar
namespace TSP.Charged
open Improvements20261105 ScoredParameters Finset Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

def SourceCase (t : ℕ) (q o e M I b : ℝ) (i : ℤ) : Prop :=
  (M = q ∧ (t ≤ 25 → q ≤ lower t ∨ upper t ≤ q ∨ incomingThreshold t ≤ 1-q-e)
    ∧ Mix t (1+e) M q b I) ∨
  (t ≤ 25 ∧ lower t ≤ M ∧ M ≤ upper t ∧ M ≤ q+coefficient t*o ∧
    (i=1 → Raw t (1+e) (q+coefficient t*o) I))

/-- The final external calculation. All counts are bounded. No sets, graphs
or sums occur in this hypothesis. -/
def BoxRows (δ : ℝ) : Prop :=
  ∀ (t : ℕ) (q o e M I b : ℝ) (i : ℤ),
    6 ≤ t → t ≤ 59 → (i=0 ∨ i=1) → 0 ≤ q → 0 ≤ o → e ≤ 1-q →
    0 < (415/2)*(e-o)-704/5 → q ≤ M → M ≤ 1 →
    Pack t (1+e) M q b → SourceCase t q o e M I b i →
    0 ≤ roomLeft δ t q o e I b i ∧
      ∀ (r : ℕ) (y u N J c : ℝ),
        2 ≤ r → r ≤ 15 → 0 ≤ y → 0 ≤ u → y ≤ N → N ≤ 1 →
        Pack r (2-(q+o)-y) N y c → targetRule r q y u N →
        Mix r (2-(q+o)-y) N y c J →
        rowTarget q o e y u (2-(q+o)-y) J 1 r ≤
          roomLeft δ t q o e I b i + (4+δ)*((r:ℝ)-1) + 2*c +
            (162/19)*((if i=1 ∧ 3 ≤ r then 1 else 0 : ℕ) : ℝ)

theorem raw_mono {k : ℕ} {a U W I : ℝ} (hu : U ≤ W) (h : Raw k a U I) : Raw k a W I := by
  obtain ⟨n,m,w,v,hn,hw,hw0,hw1,hv0,hv1,hI⟩ := h
  have hm (s : ℕ) : s*U ≤ s*W := mul_le_mul_of_nonneg_left hu (by positivity)
  have hp (s : ℕ) (x : ℝ) : pay k U s x ≤ pay k W s x := by
    have hs := (localMassSlope_bounds k).1
    have hc := (coefficient_bounds k).1
    exact min_le_min (mul_le_mul_of_nonneg_left (sub_le_sub (hm s) le_rfl) (div_nonneg hs.le hc.le)) le_rfl
  exact ⟨n,m,w,v,hn,hw,hw0,hw1.trans (hm _),hv0,hv1.trans (hm _),
    hI.trans (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (hp n w) (hp m v)) (by norm_num))) le_rfl)⟩

theorem small_of_boxes {δ : ℝ} (h : BoxRows δ) : SmallRows δ := by
  intro E A z q o e M I b i ht ht' hi hq ho he hp hM hM' ha heq hpa hs
  have hmass : (∑ f ∈ A,z f) = 1+e := by linarith only [heq]
  have hpack := pack_of_part A z ha hpa
  rw [hmass] at hpack
  have hsc : SourceCase A.card q o e M I b i := by
    rcases hs with ⟨hg,hgate,hI⟩|⟨_,h25,hlo,hhi,hbm,hI,_⟩
    · exact Or.inl ⟨hg,hgate,hmass ▸ mix_of_part A z ha hpa hI⟩
    · refine Or.inr ⟨h25,hlo,hhi,hbm.trans benchmark_le_uncapped,?_⟩
      intro hi1
      rw [← hmass]
      exact raw_mono benchmark_le_uncapped (raw_of_part A z ha hbm (hI hi1 rfl))
  obtain ⟨hl,hr⟩ := h A.card q o e M I b i ht ht' hi hq ho he hp hM hM' hpack hsc
  refine ⟨hl,?_⟩
  intro B y u N J c hr2 hr15 hy hu hyN hN hb hid hpb htarg hJ
  have hid' : (∑ f ∈ B,z f) = 2-(q+o)-y := by linarith only [hid]
  have htar := hr B.card y u N J c hr2 hr15 hy hu hyN hN
  rw [← hid'] at htar
  exact htar (pack_of_part B z hb hpb) htarg (mix_of_part B z hb hpb hJ)
end TSP.Charged
