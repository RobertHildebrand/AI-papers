import DCost
import DGraph
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

def baseC (m : ℕ) : ℝ := 8*((m:ℝ)+1)
def lossC (m : ℕ) : ℝ := 4 * (16*baseC m)^m * baseC m * 3^m
theorem boundC (m : ℕ) : (8:ℝ)^(m+1) ≤ lossC m := by
  have hc : 8 ≤ baseC m := by unfold baseC;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hh : (8:ℝ)^m ≤ (16*baseC m)^m := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have h := mul_le_mul hh hc (by norm_num) (by positivity)
  have h3 : (1:ℝ) ≤ 3^m := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  unfold lossC
  apply h.trans
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h3)
  nlinarith [show 0 ≤ (16*baseC m)^m*baseC m by positivity]

omit [DecidableEq I] in
theorem choose_cut (Q : I → ℕ) (N : ℕ) (hq : ∀ i, 0 < Q i) (hn : 0 < N) :
    ∃ s, 0 < scale Q N s ∧ (∀ t, scale Q N t ≤ scale Q N s) := by
  obtain ⟨s,_,hs⟩ := exists_max_image univ (scale Q N) univ_nonempty
  have hp : 0 < ∏ i ∈ s, (Q i:ℝ) := prod_pos fun i _ => by exact_mod_cast hq i
  exact ⟨s,Real.rpow_pos_of_pos (mul_pos (by positivity) hp) _,fun t => hs t (mem_univ _)⟩

theorem thin_lower (j : I) (b l : I → ℕ) (N : ℕ) (hb : ∀ i, 0 < b i)
    (hl : ∀ i, b i ≤ effective b l i) (le : ∀ i, effective b l i ≤ N)
    (sq : ∀ i, b j*b i ≤ 4*(effective b l i)^2) (s : Finset I)
    (ht : 0 < scale (effective b l) N s)
    (mx : ∀ t, scale (effective b l) N t ≤ scale (effective b l) N s) :
    price b l N s ≤ lossC (Fintype.card I) * cap (cube (some j)) (rect (sides b N)) := by
  let Q := effective b l
  have hq (i) : 0 < Q i := (hb i).trans_le (hl i)
  have hN := (hq j).trans_le (le j)
  have hle (i) := (hl i).trans (le i)
  have all (t : Finset I) : (N:ℝ) * (∏ i ∈ t, (Q i:ℝ)) ≤ scale Q N s ^ (t.card+2) := by
    have hp : 0 < ∏ i ∈ t, (Q i:ℝ) := prod_pos fun i _ => by exact_mod_cast hq i
    have hpos : 0 < scale Q N t := Real.rpow_pos_of_pos (mul_pos (by positivity) hp) _
    rw [← scale_pow]
    exact pow_le_pow_left₀ hpos.le (mx t) _
  have pos := boundC (Fintype.card I)
  have hpos : 0 ≤ lossC (Fintype.card I) := le_trans (by positivity) pos
  by_cases h8 : 8 ≤ N
  · obtain ⟨n,z,G,a,w,hn,hz,ha,hw,hs,hsize,hsep⟩ :=
      shaped Q b h8 hq hb hl le _ ht all ⟨s,(scale_pow Q N s).symm⟩ (baseC (Fintype.card I)) rfl
    have he := form_graph j N b Q hb hle hl sq _ rfl z G a w hn hz ha hw hs hsep
    exact hsize.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) hpos)
  have h1 : 1 ≤ scale Q N s ^ 2 := by
    have h := all ∅
    simp only [prod_empty,mul_one,card_empty,zero_add] at h
    exact (show (1:ℝ) ≤ N by exact_mod_cast hN).trans h
  have ub : volume b N ≤ 8^(Fintype.card I + 1) := by
    rw [pow_succ',volume]
    have hn : (N:ℝ) ≤ 8 := by exact_mod_cast (show N ≤ 8 by omega)
    apply mul_le_mul hn _ (by positivity) (by norm_num)
    simpa using (prod_le_prod (s:=univ) (f:=fun i => (b i:ℝ)) (g:=fun _ => (8:ℝ))
      (fun _ _ => by positivity) (fun i _ => (Nat.cast_le.mpr (hle i)).trans hn))
  have hside (i) : 0 < sides b N i := by cases i with
    | none => exact hN
    | some i => exact hb i
  exact (div_le_self (by unfold volume;positivity : 0 ≤ volume b N) h1).trans
    (ub.trans (pos.trans (le_mul_of_one_le_right hpos (by exact_mod_cast cube_pos (some j) _ hside))))
end Sector
