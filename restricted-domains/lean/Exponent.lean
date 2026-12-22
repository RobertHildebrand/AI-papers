import Examples
open Finset
noncomputable section
namespace Grid
theorem cut_order {N W V B D w r : ℝ} (hn : 1 ≤ N) (hb : 1 ≤ B) (hr : 1 ≤ r)
    (v : N^D ≤ V) (v' : V ≤ B*N^D) (u : N^w ≤ W) (u' : W ≤ B*N^w) :
    N^(D-2*w/(r+1))/B ≤ V/gainPow W r ∧ V/gainPow W r ≤ B*N^(D-2*w/(r+1)) := by
  have hp : 0 < N := by linarith
  have bp : 0 < B := by linarith
  have wp := lt_of_lt_of_le (by positivity : 0 < N^w) u
  have he : 0 ≤ 2/(r+1) := by positivity
  have he' : 2/(r+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have es : (N^w)^(2/(r+1)) = N^(2*w/(r+1)) := by
    rw [← Real.rpow_mul hp.le]; congr 1; ring
  have h1 : N^(2*w/(r+1)) ≤ gainPow W r := es.ge.trans (Real.rpow_le_rpow (by positivity) u he)
  have h2 : gainPow W r ≤ B*N^(2*w/(r+1)) := by
    apply (Real.rpow_le_rpow wp.le u' he).trans
    rw [Real.mul_rpow bp.le (by positivity),es]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hb he') (by positivity)
  rw [Real.rpow_sub hp, show N^D / N^(2*w/(r+1)) / B = N^D / (B*N^(2*w/(r+1))) by field_simp,← mul_div_assoc]
  constructor
  · exact (div_le_div_of_nonneg_left (by positivity) (by unfold gainPow; positivity) h2).trans (div_le_div_of_nonneg_right v (by unfold gainPow; positivity))
  exact (div_le_div_of_nonneg_right v' (by unfold gainPow; positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h1)

theorem table_to_real {l : List ℕ} {m u f : ℚ} {best : ℕ} (h : powerRow l m u f best)
    {N V B : ℝ} (W : ℕ → ℝ) (hn : 1 ≤ N) (hb : 1 ≤ B)
    (v : N^l.sum ≤ V) (v' : V ≤ B*N^l.sum)
    (w : ∀ i ∈ List.range l.length, N^(l.take (i+1)).sum ≤ W (i+1))
    (w' : ∀ i ∈ List.range l.length, W (i+1) ≤ B*N^(l.take (i+1)).sum) :
    (∀ i ∈ List.range l.length, N^(f:ℝ)/B ≤ V/gainPow (W (i+1)) (↑(i+1:ℕ))) ∧
    V/gainPow (W best) best ≤ B*N^(f:ℝ) := by
  obtain ⟨_,_,h0,h1,h2,h3⟩ := h
  have e (i : ℕ) (hi : i ∈ List.range l.length) :
      N^((powerCut l (i+1)):ℝ)/B ≤ V/gainPow (W (i+1)) (↑(i+1:ℕ)) ∧
      V/gainPow (W (i+1)) (↑(i+1:ℕ)) ≤ B*N^((powerCut l (i+1)):ℝ) := by
    unfold powerCut
    simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,Rat.cast_add]
    have z := cut_order (D:=(l.sum:ℝ)) (w:=((l.take (i+1)).sum:ℝ))
      (r:=((i+1:ℕ):ℝ)) hn hb (by simp) (by simpa only [Real.rpow_natCast] using v) (by simpa only [Real.rpow_natCast] using v')
      (by simpa only [Real.rpow_natCast] using w i hi) (by simpa only [Real.rpow_natCast] using w' i hi)
    simpa only [Nat.cast_add,Nat.cast_one] using z
  refine ⟨fun i hi => le_trans ?_ (e i hi).1,?_⟩
  · apply div_le_div_of_nonneg_right _ (by linarith)
    apply Real.rpow_le_rpow_of_exponent_le hn
    exact_mod_cast h3 i hi
  have he := (e (best-1) (List.mem_range.mpr (by omega))).2
  rwa [Nat.sub_add_cancel h0,h2] at he
end Grid
