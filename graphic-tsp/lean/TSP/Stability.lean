import TSP.BoxRows
namespace TSP.Charged
set_option maxHeartbeats 6000000

/-- Separation from the 11-back equality case in the clipped branch. -/
theorem clipped_stability (k : ℕ) (hk : 6 ≤ k) (h25 : k ≤ 25)
    {q o g : ℝ} (ho : 0 ≤ o) (hg : 0 ≤ g)
    (hm : 2-q-g ≤ k*(q+57/100*o)) :
    (560/519)*(415/2*(1-q-o-g)-704/5)+24*(1-q)-(20720/519)*(q+g)
      + 50*o + 100*g + 10*(k*(q+57/100*o)+q+g-2)
      + (if k=11 then 0 else 3/10) ≤ 4*((k:ℝ)+1) := by
  interval_cases k <;> norm_num at hm ⊢ <;> linarith only [hm,ho,hg]

/-- At fixed count of positive ramps, push mass to those entries first,
then maximize the remaining payment at its kink, clipped to the mass interval. -/
theorem count_majorant {d p U a A n m w v : ℝ}
    (hd : 0 ≤ d) (hp : 0 < p) (hs : 96*p ≤ 684-96*d)
    (hw : w ≤ n*U) (ha : a ≤ w+v) (hA : w+v ≤ A) (hv : 0 ≤ v) :
    let W := min (n*U) A
    let V := min (A-W) (max (a-W) (m*U*d/(d+p)))
    684*w+96*(min (d*(n*U-w)) (p*w)+min (d*(m*U-v)) (p*v)) ≤
      684*W+96*(min (d*(n*U-W)) (p*W)+min (d*(m*U-V)) (p*V)) := by
  intro W V
  have hwW : w ≤ W := le_min hw (by linarith only [hv,hA])
  have h1 : min (d*(n*U-w)) (p*w) ≤ min (d*(n*U-W)) (p*W) + d*(W-w) := by
    rcases min_choice (d*(n*U-W)) (p*W) with h|h
    · rw [h]; linarith only [min_le_left (d*(n*U-w)) (p*w)]
    · rw [h]; linarith only [min_le_right (d*(n*U-w)) (p*w),
         mul_nonneg (add_nonneg hd hp.le) (sub_nonneg.mpr hwW)]
  have hvW : a-W ≤ v := by linarith only [hwW,ha]
  have h2 : min (d*(m*U-v)) (p*v) ≤ min (d*(m*U-V)) (p*V) + p*(W-w) := by
    have hx : 0 ≤ p*(W-w) := mul_nonneg hp.le (sub_nonneg.mpr hwW)
    have hk : m*U*d/(d+p)*(d+p) = m*U*d := div_mul_cancel₀ _ (by positivity)
    rcases min_choice (A-W) (max (a-W) (m*U*d/(d+p))) with h|h
    · have hVa : V = A-W := h
      rw [hVa]
      rcases le_total (A-W) (m*U*d/(d+p)) with hl|hl
      · rw [min_eq_right (by linarith only [hk, mul_le_mul_of_nonneg_right hl (show 0 ≤ d+p by positivity)] :
          p*(A-W) ≤ d*(m*U-(A-W)))]
        linarith only [min_le_right (d*(m*U-v)) (p*v),mul_le_mul_of_nonneg_left hA hp.le]
      have hval : A-W ≤ max (a-W) (m*U*d/(d+p)) := h.symm.le.trans (min_le_right _ _)
      rcases le_max_iff.mp hval with hx'|hx'
      · rw [min_eq_left (by linarith only [hk, mul_le_mul_of_nonneg_right hl (show 0 ≤ d+p by positivity)] :
          d*(m*U-(A-W)) ≤ p*(A-W))]
        linarith only [hx,min_le_left (d*(m*U-v)) (p*v),mul_le_mul_of_nonneg_left (hx'.trans hvW) hd]
      · rw [min_eq_right (by linarith only [hk,mul_le_mul_of_nonneg_right hx' (show 0 ≤ d+p by positivity)] :
          p*(A-W) ≤ d*(m*U-(A-W)))]
        linarith only [min_le_right (d*(m*U-v)) (p*v),mul_le_mul_of_nonneg_left hA hp.le]
    · have hVa : V = max (a-W) (m*U*d/(d+p)) := h
      rw [hVa]
      rcases le_total (a-W) (m*U*d/(d+p)) with hl|hl
      · rw [max_eq_right hl]
        have he : d*(m*U-m*U*d/(d+p)) = p*(m*U*d/(d+p)) := by linarith only [hk]
        rw [he,min_self]
        rcases le_total v (m*U*d/(d+p)) with hv'|hv'
        · exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hv' hp.le).trans (le_add_of_nonneg_right hx))
        · linarith only [he,hx,min_le_left (d*(m*U-v)) (p*v), mul_le_mul_of_nonneg_left hv' hd]
      · rw [max_eq_left hl, min_eq_left (by linarith only [hk,mul_le_mul_of_nonneg_right hl (show 0 ≤ d+p by positivity)] :
          d*(m*U-(a-W)) ≤ p*(a-W))]
        linarith only [hx,min_le_left (d*(m*U-v)) (p*v),mul_le_mul_of_nonneg_left hvW hd]
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hwW)]
end TSP.Charged

namespace TSP.Charged

/-- Combining the two estimates if there is an extra cent per positive pair.
The hypothesis on the strengthened ledger is explicit. -/
theorem separated_rate {ell L D H : ℝ} (hD : 0 ≤ D)
    (h2 : 9041*ell ≤ 12524*L-2816*D-6966+20*H)
    (h3 : 10481*ell ≤ 14524*L-8166+(20*(20720/519)-576)*D-20*(41/519+1/6670)*H) :
    38759526679*ell ≤ 53709604756*L-30177094554-1461504*D ∧
    (53709604756:ℝ)/38759526679 < 100643/72629 := by
  constructor
  · linarith only [h2,h3,hD]
  · norm_num

theorem leaf_margin :
    ((61/5:ℝ)+1/100+(1+41/519)*(415/2-704/5))^2 < 6640*(1+41/519) := by norm_num

end TSP.Charged

namespace TSP.Charged
theorem exceptional_charge {q o g p F : ℝ} (hp : p ≤ g) (hg : 0 ≤ g) (ho : 0 ≤ o)
    (hm : 2-q-g ≤ 11*(q+57/100*o)) (hf : F = (415/2)*(1-q-o-g)-704/5) :
    F/6670 ≤ 100*g + (1/200)*max (1-20000*p) 0 := by
  linarith only [hp,hg,ho,hm,hf,le_max_left (1-20000*p) 0]

theorem weighted_rate {ell L D H E : ℝ}
    (h2 : 9041*ell ≤ 12524*L-2816*D-6966+20*H)
    (h3 : 10481*ell ≤ 14524*L-8166+(20*(20720/519)-576)*D-20*(41/519+1/6670)*H+E/10) :
    38759526679*ell ≤ 53709604756*L-30177094554-1461504*D+346173*E := by
  linarith only [h2,h3]
end TSP.Charged
