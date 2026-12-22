import Fixed
import Examples
open Finset
noncomputable section
namespace Grid

def fiveList (N : ℕ) (i : Option Bool) : List ℕ :=
  if i = some false then [1] else [N,1]
def fiveM (N : ℕ) (i : Option Bool) := if i = some false then 1 else N+1
def fiveQ (N : ℕ) (i : Bool) := if i then N^2 else N

theorem five_actual (N : ℕ) (h : 2 ≤ N) :
    Fintype.card (Col (fiveList N)) = 5 ∧
    ∃ (s : Finset Bool) (P : Finset (Col (fiveList N) → ℝ)),
      (∀ t, cost (fiveQ N) (N^2) s ≤ cost (fiveQ N) (N^2) t) ∧
      P.Nonempty ∧ P ⊆ rect (fun _ => N) ∧
      Profile (mat (fiveList N)) (some false) (fiveM N) ∧
      ∀ pos : Bool, cost (fiveQ N) (N^2) s ≤ constD 2 * 2^3 *
        ((criticalRegions P (mat (fiveList N)) (chart (some false) pos)).ncard:ℝ) := by
  constructor
  · rw [Fintype.card_sigma,Fintype.sum_option,Fintype.sum_bool]
    simp [fiveList]
  have eq := (five_width N h).1
  have hs (i) : fiveQ N i = (N-1)*fiveM N (some i)+1 := by
    cases i <;> simp [fiveQ,fiveM,eq]; omega
  have hm (i) : fiveQ N i ≤ N^2 := by
    cases i <;> simp [fiveQ]
    nlinarith
  have hl (i) : (fiveList N i).sum = fiveM N i ∧
      (0 < fiveM N i → 1 ∈ fiveList N i) ∧ Full (N-1) (fiveList N i) := by
    unfold fiveList fiveM
    split
    · exact ⟨by simp,fun _ => by simp,one_block⟩
    exact ⟨by simp,fun _ => by simp,two_block N h⟩
  obtain ⟨s,P,hmin,hn,hp,prof,_,hc⟩ := fixed_matrix (N-1) (by omega) (fiveM N)
    (some false) (fun i _ => by unfold fiveM; split <;> omega) (N^2) (fiveQ N)
    eq.symm hs hm (fiveList N) hl
  rw [show N-1+1 = N by omega] at hp
  refine ⟨s,P,hmin,hn,hp,prof,fun pos => ?_⟩
  rw [regions_equal]
  simpa only [Fintype.card_bool] using hc pos
end Grid
