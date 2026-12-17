import Best
open Finset
noncomputable section
namespace ContinuousLot
variable (s : Stream) {U t : ℝ} {n : ℕ}
theorem relax {u v : ℝ} (h : Fits s.m n s.p t u U) (e : u ≤ v) :
    Fits s.m n s.p t v U := by
  obtain ⟨hy,l,g,k,ste⟩ := h
  refine ⟨le_trans hy e,l,g,k,?_⟩
  intro j hj
  obtain ⟨x,y,r,a,b,hx,he⟩ := ste j hj
  exact ⟨x,y,r,a,b,hx,le_trans he ((div_le_div_iff_of_pos_right s.hp).mpr (by linarith))⟩

theorem pad (h : Fits s.m n s.p t t U) :
    Fits s.m (n+1) s.p t 0 U := by
  obtain ⟨_,l,g,k,ste⟩ := h
  let v : ℕ → List ℝ := fun j => l (j-1)
  refine ⟨le_rfl,v,g,k,?_⟩
  rintro (_|j) hj
  · change Step (l 0) (l 0) ((0+(l 0).sum+(0:ℕ)*t)/s.p)
    rw [g]
    have hm : s.m = (s.m-1)+1 := by have := s.hm; omega
    rw [hm,List.replicate_succ]
    exact ⟨0,0,_,.refl _,.refl _,le_rfl,by simp⟩
  · simp only [v,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [show 0+(l j).sum+(j+1:ℝ)*t = t+(l j).sum+j*t by ring]
    exact ste j (by omega)

def clipped (U t : ℝ) (n : ℕ) := max 0 (tail s U t n)
theorem allSlots (hu : 0 ≤ U) (ht : 0 < t) (hn : 0 < n) :
    Fits s.m n s.p t (clipped s U t n) U ∧
    ∀ y, Fits s.m n s.p t y U → clipped s U t n ≤ y := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : 0 ≤ tail s U t (n+1)
    · unfold clipped; rw [max_eq_right e]; exact fixed s hn ht.le e
    unfold clipped; rw [max_eq_left (le_of_not_ge e)]
    refine ⟨?_,fun _ h => h.1⟩
    have hp : 0 < n := by
      by_cases h : n = 0
      · subst n; rw [first] at e; exact False.elim (e (mul_nonneg s.hp.le hu))
      · omega
    apply pad
    apply relax s (ih hp).1
    exact max_le ht.le (le_of_not_ge (fun a => e ((next s hp).mpr a)))

theorem allConvex (ht : 0 < t) (hn : 0 < n) :
    cost t (clipped s U t) n - cost t (clipped s U t) (n+1) ≥
    cost t (clipped s U t) (n+1) - cost t (clipped s U t) (n+2) := by
  by_cases e : 0 ≤ tail s U t (n+2)
  · have b := (earlier s ht.le (Nat.succ_pos n) (by omega) e).1
    have a := (earlier s ht.le hn (by omega) e).1
    simpa only [cost,clipped,max_eq_right e,max_eq_right b,max_eq_right a]
      using (realConvex s U t ht n hn e).1
  unfold cost clipped
  rw [max_eq_left (le_of_not_ge e)]
  push_cast
  by_cases b : 0 ≤ tail s U t (n+1)
  · rw [max_eq_right b]
    have l : tail s U t (n+1) ≤ t := le_of_not_ge (fun h => e ((next s (Nat.succ_pos n)).mpr h))
    linarith [decrease s hn b,le_max_right (0:ℝ) (tail s U t n)]
  · rw [max_eq_left (le_of_not_ge b)]
    linarith [le_max_left (0:ℝ) (tail s U t n)]

theorem stopBound (ht : 0 < t) (hn : 0 < n) (h : 0 ≤ tail s U t n) :
    (n:ℝ) ≤ 1 + s.p*U/t := by
  have e := (earlier s ht.le (show 0 < 1 by omega) hn h).2
  unfold cost at e
  rw [first,Nat.cast_one] at e
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  linarith
#print axioms allSlots
#print axioms allConvex
end ContinuousLot
