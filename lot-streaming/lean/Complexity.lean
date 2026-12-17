import Search
namespace Lot
variable (P : Data) (m U N : Nat)
-- Slot updates over all tested midpoints. Reconstruction adds at most N.
def work (l h : Nat) : Nat :=
  if l < h then
    let z := (l+h)/2
    min N (z/P.b) + if test P m U N z then work l z else work (z+1) h
  else 0
termination_by h-l
decreasing_by all_goals omega

theorem bound (l h k : Nat) (size : h-l+1 ≤ 2^k) : work P m U N l h ≤ k*N := by
  induction k generalizing l h with
  | zero =>
    simp at size
    rw [work,ite_eq_right (by omega)]
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at size
    rw [work,Nat.succ_mul]
    by_cases b : l < h
    · rw [ite_eq_left b]
      dsimp only
      split
      · have := ih l ((l+h)/2) (by omega); omega
      · have := ih ((l+h)/2+1) h (by omega); omega
    · rw [ite_eq_right b]; omega
#print axioms bound
end Lot
namespace Lot
variable (P : Data) (m U N : Nat)
theorem initialLower (hU : 0 < U) {Z : Nat} (h : Feasible P m U N Z) :
    P.b + P.a ≤ Z := by
  obtain ⟨k,y,_,eq,path⟩ := h
  cases path with
  | done e => rw [zeroSum] at e; omega
  | @step k _ _ x r w pick _ strict fits rest =>
    specialize strict rfl
    unfold cap at fits
    rw [zeroSum,Nat.zero_mul,Nat.add_zero] at fits
    have h := (Nat.le_div_iff_mul_le P.ha).mp (show 1 ≤ y/P.a by omega)
    rw [Nat.one_mul] at h
    rw [Nat.succ_mul] at eq
    omega

theorem accelerated (hU : 0 < U) (hN : 0 < N) (k : Nat) (hk : U*P.a+1 ≤ 2^k) :
    let l := P.b+P.a
    let h := P.b+U*P.a
    let z := search P m U N l h
    Feasible P m U N z ∧ (∀ i, i < z → ¬Feasible P m U N i) ∧ work P m U N l h ≤ k*N := by
  intro l h z
  have g := (optimum P m U N hN).1
  have small (u v : Nat) (uv : u ≤ v) : search P m U N u v ≤ v := by
    induction u,v using search.induct P m U N with
    | case1 u v lt mid yes ih =>
      rw [search,ite_eq_left lt]; dsimp only; rw [ite_eq_left yes]
      exact Nat.le_trans (ih (by omega)) (by omega)
    | case2 u v lt mid no ih =>
      rw [search,ite_eq_left lt]; dsimp only; rw [ite_eq_right no]; exact ih (by omega)
    | case3 u v le => rw [search,ite_eq_right le]; omega
  have top : Feasible P m U N h := monotone P g (small 0 h (Nat.zero_le _))
  have bot : ∀ i, i < l → ¬Feasible P m U N i := by
    intro i hi f
    exact Nat.not_le_of_lt hi (initialLower P m U N hU f)
  have b := minimal P m U N l h top bot
  exact ⟨b.1,b.2,bound P m U N l h k (by unfold l h; omega)⟩
#print axioms accelerated
end Lot
