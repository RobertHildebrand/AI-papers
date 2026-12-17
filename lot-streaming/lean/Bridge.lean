import Lot
import RealShop
open ContinuousLot
namespace Bridge
variable (P : Lot.Data) (m y : ℕ)
noncomputable def loads (l : List ℕ) := l.map (fun i : ℕ => (i : ℝ))
theorem castLoads (l : List ℕ) : (loads l).sum = (l.sum : ℝ) := by
  induction l with
  | nil => simp [loads]
  | cons x l ih => simp [loads] at ih ⊢

noncomputable def c (j : ℕ) : ℝ :=
  ↑((y+j*P.b+Lot.gamma P m j y*P.d)/P.a : ℕ)

theorem bridge (n : ℕ) :
    ∃ l : List ℕ, loads l = queue (m+1) n (c P m y) ∧
      ∀ k, Lot.gamma P m (n+k) y = Lot.greedy P k (y+n*P.b) l := by
  induction n with
  | zero =>
    refine ⟨Lot.empty m,by simp [emptyQ,loads,Lot.empty],fun k => by simp [Lot.gamma]⟩
  | succ n ih =>
    obtain ⟨l,eq,ih⟩ := ih
    have len : l.length = m+1 := by
      simpa [loads,queue] using congrArg List.length eq
    cases l with
    | nil => simp at len
    | cons x r =>
      let v := Lot.cap P (y+n*P.b) (x::r)
      refine ⟨r ++ [v],?_,?_⟩
      · have val : (v:ℝ) = c P m y n := by
          have e := ih 0
          simp [Lot.greedy] at e
          unfold c
          rw [e]
          rfl
        unfold loads queue at eq ⊢
        rw [List.ofFn_succ] at eq
        rw [List.ofFn_succ']
        simp only [List.map_cons,List.cons.injEq,Fin.val_succ] at eq
        rw [List.map_append,eq.2,List.concat_eq_append]
        simp only [List.map_cons,List.map_nil,val,Fin.val_castSucc,Fin.val_last,
          show ∀ j, n+1+j = n+(j+1) by intro j; omega,
          show ¬ n+(m+1) < m+1 by omega,ite_false,Nat.add_sub_cancel]
      · intro k
        rw [show n+1+k = n+(k+1) by omega,ih,Lot.greedy,Nat.succ_mul,
          ← Nat.add_assoc]
theorem rolling (n : ℕ) :
    (Lot.gamma P m n y : ℝ) = roll (m+1) (c P m y) n := by
  obtain ⟨l,h,eq⟩ := bridge P m y n
  specialize eq 0
  simp only [Nat.add_zero,Lot.greedy] at eq
  rw [eq,← castLoads,h,countQ (Nat.succ_pos _)]
#print axioms rolling
end Bridge
