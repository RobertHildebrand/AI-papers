import Lot
namespace Lot
variable (P : Data) (m U N : Nat)
def test (B : Nat) : Bool :=
  let k := min N (B/P.b)
  decide (U ≤ gamma P m k (B-k*P.b))
theorem correct (B : Nat) : test P m U N B = true ↔ Feasible P m U N B := by
  have h : (min N (B/P.b))*P.b ≤ B := (Nat.le_div_iff_mul_le P.hb).mp (by omega)
  simp [test,deadline,Accept,h]

def search (l h : Nat) : Nat :=
  if l < h then
    let z := (l+h)/2
    if test P m U N z then search l z else search (z+1) h
  else h
termination_by h-l
decreasing_by all_goals omega

theorem minimal (l h : Nat) (top : Feasible P m U N h)
    (bot : ∀ i, i < l → ¬Feasible P m U N i) :
    Feasible P m U N (search P m U N l h) ∧
    ∀ i, i < search P m U N l h → ¬Feasible P m U N i := by
  induction l,h using search.induct P m U N with
  | case1 l h lt z yes ih =>
    rw [search, ite_eq_left lt]; dsimp only; rw [ite_eq_left yes]
    exact ih ((correct P m U N z).mp yes) bot
  | case2 l h lt z no ih =>
    rw [search, ite_eq_left lt]; dsimp only; rw [ite_eq_right no]
    exact ih top (fun i hi f => no ((correct P m U N z).mpr
      (monotone P f (by omega))))
  | case3 l h le =>
    rw [search, ite_eq_right le]
    exact ⟨top, fun i hi => bot i (by omega)⟩

theorem optimum (hN : 1 ≤ N) :
    let b := search P m U N 0 (P.b + U*P.a)
    Feasible P m U N b ∧ ∀ i, i < b → ¬Feasible P m U N i := by
  apply minimal
  · by_cases hu : U = 0
    · exact ⟨0,P.b+U*P.a,Nat.zero_le _,by simp,.done ((zeroSum m).trans hu.symm)⟩
    refine ⟨1,U*P.a,hN,by simp [Nat.add_comm],?_⟩
    unfold empty
    rw [List.replicate_succ]
    refine .step (.refl _) (w := U) (Nat.zero_le _) (by omega) ?_ (.done ?_)
    · apply (Nat.le_div_iff_mul_le P.ha).mpr; omega
    · have h := zeroSum m
      unfold empty at h
      rw [List.replicate_succ,List.sum_cons] at h
      rw [List.sum_cons]; omega
  · intro i hi; omega

#print axioms optimum
#eval search ⟨2,2,1,by decide,by decide⟩ 2 50 50 0 102
end Lot
