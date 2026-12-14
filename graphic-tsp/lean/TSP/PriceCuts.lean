import TSP.Reserves
namespace TSP.Charged
open Improvements20261105 ScoredParameters
set_option maxHeartbeats 5000000

theorem prices {t : ℕ} {a U I d : ℝ} (h : Raw t a U I) (hd : localMassSlope t / coefficient t = d)
    (hd0 : 0 ≤ d) (hd4 : d ≤ 4) (ha : 0 ≤ a) (ha2 : a ≤ 2) (hU : U ≤ 161/500) :
    ∃ (n : ℕ) (w : ℝ), n ≤ 8 ∧ n ≤ t ∧ w ≤ n*U ∧ w ≤ a ∧
      19*I+132 ≤ 684*w-162*n+96*d*(t*U-a) ∧
      19*I+132 ≤ 684*w-162*n+96*(100/57)*a ∧
      19*I+132 ≤ 684*w-162*n+96*d*(n*U-w)+96*(100/57)*(a-w) ∧
      19*I+132 ≤ 96*(100/57)*a+5*t := by
  obtain ⟨n,m,w,v,hk,hm,hw,hw',hv,hv',hI⟩ := h
  subst t a
  unfold pay massSlope at hI
  rw [hd] at hI
  have hnU : w ≤ (n:ℝ)*(161/500) := hw'.trans (mul_le_mul_of_nonneg_left hU (by positivity))
  have h1 := min_le_left (d*(n*U-w)) (100/57*w)
  have h2 := min_le_right (d*(n*U-w)) (100/57*w)
  have h3 := min_le_left (d*(m*U-v)) (100/57*v)
  have h4 := min_le_right (d*(m*U-v)) (100/57*v)
  have hc : 19*I+132 ≤ 96*(100/57)*(w+v)+5*((n:ℝ)+m) := by
    linarith only [hI,h1,h4, hnU, mul_le_mul_of_nonneg_right hd4 (sub_nonneg.mpr hw'),
      mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α:=ℝ) n),
      Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]
  by_cases h8 : n ≤ 8
  · refine ⟨n,w,h8,by omega,hw',by linarith,?_,?_,?_,?_⟩
    all_goals push_cast; linarith only [hI,h1,h2,h3,h4,hc]
  have hn : (9:ℝ) ≤ n := by exact_mod_cast (show 9 ≤ n by omega)
  refine ⟨0,0,by decide,by omega,by simp,ha,?_,?_,?_,?_⟩
  all_goals push_cast; linarith only [hI,h1,h2,h3,h4,hc,hn,ha2,hv]

theorem wide_prices {t : ℕ} {a U I : ℝ} (h : Raw t a U I) (ht : 11 ≤ t)
    (ha : 0 ≤ a) (ha2 : a ≤ 2) (hU : U ≤ 161/500) :
    19*I+132 ≤ 96*(100/57)*a+5*t ∧
    ∃ k : ℕ, (k=0 ∨ k=t) ∧
      19*I+132 ≤ (684*U-162)*k+320*(t*U-a) ∧
      19*I+132 ≤ (684*U-162)*k+96*(100/57)*a := by
  have hd : localMassSlope t / coefficient t ≤ 10/3 := by
    unfold localMassSlope coefficient upper
    split_ifs <;> first | omega | norm_num
  have hd0 := div_nonneg (localMassSlope_bounds t).1.le (coefficient_bounds t).1.le
  obtain ⟨n,w,_,hnt,hw,_,h1,h2,_,h3⟩ := prices h rfl hd0 (by linarith) ha ha2 hU
  have hp : a ≤ t*U := by
    obtain ⟨j,m,z,v,hk,hv,_,hz,_,hv',_⟩ := h
    subst t; push_cast; linarith
  have hh := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hp)
  have ht' : (n:ℝ) ≤ t := by exact_mod_cast hnt
  refine ⟨h3,?_⟩
  rcases le_total (684*U-162) 0 with hu|hu
  · refine ⟨0,Or.inl rfl,?_,?_⟩
    all_goals push_cast; linarith only [h1,h2,hw,hh,mul_nonpos_of_nonpos_of_nonneg hu (Nat.cast_nonneg (α:=ℝ) n)]
  · refine ⟨t,Or.inr rfl,?_,?_⟩
    all_goals linarith only [h1,h2,hw,hh,mul_le_mul_of_nonneg_left ht' hu]
end TSP.Charged
