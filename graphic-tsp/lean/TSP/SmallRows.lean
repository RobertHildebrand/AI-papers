import TSP.Wrap
import TSP.Clipped
namespace TSP.Charged
open Improvements20261105 ScoredParameters Finset Classical
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

noncomputable def roomLeft (δ t q o e I b : ℝ) (i : ℤ) : ℝ :=
  (4+δ)*(t+1)+2*b - (1+41/519)*((415/2)*(e-o)-704/5) -
    (if i=0 then 84*(1-q-e) else 24*(1-q)+I)

/-- Two checks with bounded counts. Only the source with its raw option and the
selected target are needed. All sets index real numbers with pointwise bounds. -/
def SmallRows (δ : ℝ) : Prop :=
  ∀ (E : Type) (A : Finset E) (z : E → ℝ) (q o e M I b : ℝ) (i : ℤ),
    6 ≤ A.card → A.card ≤ 59 → (i = 0 ∨ i = 1) →
    0 ≤ q → 0 ≤ o → e ≤ 1-q → 0 < (415/2)*(e-o)-704/5 →
    q ≤ M → M ≤ 1 → (∀ f ∈ A, 0 ≤ z f ∧ z f ≤ M) →
    (∑ f ∈ A, z f) - 1 = e → rowPart A z q M b →
    sourceRule A z q o M (1-q-e) I i 1 →
    0 ≤ roomLeft δ A.card q o e I b i ∧
      ∀ (B : Finset E) (y u N J c : ℝ),
        2 ≤ B.card → B.card ≤ 15 → 0 ≤ y → 0 ≤ u → y ≤ N → N ≤ 1 →
        (∀ f ∈ B, 0 ≤ z f ∧ z f ≤ N) → q+o+y+(∑ f ∈ B, z f) = 2 →
        rowPart B z y N c → targetRule B.card q y u N → J ≤ mixedBound B z →
        rowTarget q o e y u (∑ f ∈ B, z f) J 1 B.card ≤
          roomLeft δ A.card q o e I b i + (4+δ)*((B.card:ℝ)-1) + 2*c +
            (162/19)*((if i=1 ∧ 3 ≤ B.card then 1 else 0 : ℕ) : ℝ)

theorem arithmetic_of_small {δ : ℝ} (hδ : 0 ≤ δ) (h : SmallRows δ) : Arithmetic δ := by
  intro E A B z q o e y u M N I J b c i j ht hr hi hj hq ho hy hu he hp hqM hM hyN hN
    ha hb heq hid hpa hpb hs htarg hJ
  have hb0 := hpa.1
  have hc0 := hpb.1
  have hr' : (1:ℝ) ≤ B.card := by exact_mod_cast hr
  have hδ' := mul_nonneg hδ (show (0:ℝ) ≤ (A.card:ℝ)+B.card by positivity)
  have hcredit : 0 ≤ (162/19:ℝ)*((if i=1 ∧ j=1 ∧ 3 ≤ A.card ∧ 3 ≤ B.card then 1 else 0 : ℕ) : ℝ) := by positivity
  have ht56 : rowTarget q o e y u (∑ f ∈ B, z f) J j B.card ≤ 56 := by
    unfold rowTarget
    split
    · norm_num
    · exact min_le_left _ _
  by_cases hbig : 60 ≤ A.card
  · have ht' : (60:ℝ) ≤ A.card := by exact_mod_cast hbig
    have hs56 : (if i=0 then 60*(1-q-e) else min 56 (24*((∑ f ∈ A, z f)-1)+I)) ≤ 56 := by
      split
      · linarith only [hp,hq,ho]
      · exact min_le_left _ _
    linarith only [ht',hr',hb0,hc0,hδ',hcredit,ht56,hs56,hp,hq,ho,he]
  by_cases hraw : sourceRule A z q o M (1-q-e) I i 1
  · obtain ⟨hroom,htest⟩ := h E A z q o e M I b i ht (by omega) hi hq ho he hp hqM hM ha heq hpa hraw
    have hpaid : rowTarget q o e y u (∑ f ∈ B, z f) J j B.card ≤
          roomLeft δ A.card q o e I b i + (4+δ)*((B.card:ℝ)-1) + 2*c +
            (162/19)*((if i=1 ∧ j=1 ∧ 3 ≤ A.card ∧ 3 ≤ B.card then 1 else 0 : ℕ) : ℝ) := by
      have hδr := mul_nonneg hδ (sub_nonneg.mpr hr')
      by_cases hzero : j=0 ∨ B.card = 1
      · rw [rowTarget, if_pos hzero]
        linarith only [hr',hδr,hroom,hc0,hcredit]
      by_cases hrg : 16 ≤ B.card
      · have hr16 : (16:ℝ) ≤ B.card := by exact_mod_cast hrg
        linarith only [hr16,hδr,hroom,hc0,hcredit,ht56]
      have hj1 : j = 1 := by omega
      have ht3 : 3 ≤ A.card := by omega
      simp only [hj1,ht3,true_and]
      exact htest B y u N J c (by omega) (by omega) hy hu hyN hN hb hid hpb htarg hJ
    unfold roomLeft at hpaid
    by_cases hi0 : i=0
    · rw [if_pos hi0] at hpaid ⊢
      linarith only [hpaid]
    rw [if_neg hi0] at hpaid ⊢
    linarith only [hpaid,heq,min_le_right (56:ℝ) (24*((∑ f ∈ A, z f)-1)+I)]
  have hj0 : j=0 := hj.resolve_right (fun hj1 => hraw (hj1 ▸ hs))
  rcases hs with hgreedy|⟨h4,h25,hlo,hhi,hbm,_,hmax⟩
  · exact (hraw (Or.inl hgreedy)).elim
  have hi1 : i=1 := by
    by_contra hi'
    exact hraw (Or.inr ⟨h4,h25,hlo,hhi,hbm,fun he' => (hi' he').elim,hmax⟩)
  have hclip := (le_max_iff.mp hmax).resolve_left (fun hI =>
    hraw (Or.inr ⟨h4,h25,hlo,hhi,hbm,fun _ _ => hI,hmax⟩))
  have hc : coefficient A.card ≤ 57/100 := by unfold coefficient; split_ifs <;> norm_num
  have hm : M ≤ q+57/100*o :=
    (hbm.trans benchmark_le_uncapped).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc ho))
  have hpack : (∑ f ∈ A, z f) ≤ (A.card:ℝ)*(q+57/100*o) := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=A) (fun f hf => (ha f hf).2.trans hm)
  have hch := clipped_scalar A.card (by omega) (q:=q) (g:=1-q-e) ho (sub_nonneg.mpr he)
    (by linarith only [hpack,heq])
  rw [rowTarget,if_pos (Or.inl hj0), if_neg (show i ≠ 0 by omega)]
  linarith only [hch,hclip,heq,hr',hδ',hcredit,hb0,hc0,min_le_right (56:ℝ) (24*((∑ f ∈ A, z f)-1)+I)]
end TSP.Charged
