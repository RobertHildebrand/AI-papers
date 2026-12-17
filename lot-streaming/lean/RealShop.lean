import Flow
noncomputable section
namespace ContinuousLot
open Finset
theorem emptyQ (m : ℕ) (c : ℕ → ℝ) : queue m 0 c = List.replicate m 0 := by
  apply List.ext_getElem
  · simp [queue]
  · intro i h _
    simp [queue]

theorem countQ {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (n : ℕ) :
    (queue m n c).sum = roll m c n := by
  induction n with
  | zero => simp [emptyQ,roll]
  | succ n ih =>
    obtain ⟨r,l,h⟩ := transition hm n c
    rw [l,List.sum_cons] at ih
    rw [h.sum_eq,List.sum_cons,diff]
    linarith

def Fits (m n : ℕ) (p t y U : ℝ) :=
  0 ≤ y ∧ ∃ l : ℕ → List ℝ, l 0 = List.replicate m 0 ∧ (l n).sum = U ∧
    ∀ j < n, Step (l j) (l (j+1)) ((y + (l j).sum + j*t)/p)

variable (s : Stream)
def cap (t y : ℝ) (j : ℕ) := (y+S s t y j+j*t)/s.p

theorem sumcap (t y : ℝ) (j : ℕ) : roll s.m (cap s t y) j = S s t y j :=
  (formula s t y j).symm

theorem monoCap {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) :
    Monotone (cap s t y) ∧ 0 ≤ cap s t y 0 := by
  constructor
  · apply monotone_nat_of_le_succ
    intro n
    have a := mul_le_mul_of_nonneg_right (increasing s (Nat.lt_succ_self n)).le hy
    have h0 : 0 ≤ s.P n := by simpa [s.zero] using (increasing s).monotone (Nat.zero_le n)
    have b := mul_nonneg h0 ht
    unfold cap S
    rw [div_le_div_iff_of_pos_right s.hp,qstep]
    push_cast; linarith
  · apply div_nonneg _ s.hp.le
    simpa [S,Q,s.zero] using hy

theorem capacity {n : ℕ} {t y U : ℝ} (ht : 0 ≤ t)
    (h : Fits s.m n s.p t y U) : U ≤ S s t y n := by
  obtain ⟨hy,l,init,eq,steps⟩ := h
  obtain ⟨mc,h0⟩ := monoCap s ht hy
  have tr (k : ℕ) (hk : k ≤ n) : Trace s.m k l (cap s t y) := by
    induction k with
    | zero => exact ⟨init,by simp⟩
    | succ k ih =>
      specialize ih (by omega)
      refine ⟨init,?_⟩
      intro j hj
      by_cases e : j < k
      · exact ih.2 j e
      have hh := windowBound ih mc h0
      rw [sumcap] at hh
      have : j = k := by omega
      subst j
      obtain ⟨a,b,r,f,g,ab,bh⟩ := steps k hk
      refine ⟨a,b,r,f,g,ab,le_trans bh ?_⟩
      unfold cap
      rw [div_le_div_iff_of_pos_right s.hp]
      linarith
  rw [← eq,← sumcap]
  exact windowBound (tr n le_rfl) mc h0

theorem realize {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (n : ℕ) :
    Fits s.m n s.p t y (S s t y n) := by
  let c := cap s t y
  have sums (k : ℕ) : (queue s.m k c).sum = S s t y k :=
    (countQ s.hm c k).trans (sumcap s t y k)
  refine ⟨hy,fun j => queue s.m j c,emptyQ _ _,sums n,?_⟩
  intro j _
  rw [sums]
  obtain ⟨r,e,h⟩ := transition s.hm j c
  refine ⟨if j < s.m then 0 else c (j-s.m),c j,r,by dsimp only; rw [e],h,?_,le_rfl⟩
  obtain ⟨mc,h0⟩ := monoCap s ht hy
  split
  · exact le_trans h0 (mc (Nat.zero_le _))
  · exact mc (Nat.sub_le _ _)

theorem fixed {n : ℕ} {t U : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (hy : 0 ≤ tail s U t n) :
    Fits s.m n s.p t (tail s U t n) U ∧
    ∀ y, Fits s.m n s.p t y U → tail s U t n ≤ y := by
  constructor
  · have h := realize s ht hy n
    rwa [reaches s U t hn] at h
  intro y h
  have e := capacity s ht h
  unfold S at e
  unfold tail
  rw [div_le_iff₀ (pos s n hn)]
  linarith
#print axioms fixed
end ContinuousLot
