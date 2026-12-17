import Sharp
open MeasureTheory Delta Set Matrix
noncomputable section
namespace Radial
variable {n m : ℕ} {A : Fin m → IV n} {κ D : ℝ}

theorem mahler_delta (b : IV m) (rank : ∃ f, (rows (realRows A) f).det ≠ 0)
    (minors : ∀ f, |(rows (realRows A) f).det| ≤ D)
    (lower : Mahler n)
    (upper : UpperProduct n κ) (rowVol : BodyVolume n κ) :
    (vertices A b).ncard ≤ {x | irred A b x}.ncard ∧
    ({x | irred A b x}.ncard : ℝ) ≤ (n.factorial:ℝ)^2 * κ^3 * g n * D := by
  obtain ⟨hv,h⟩ := sharp_delta b rank minors (by positivity) lower upper rowVol
  refine ⟨hv,h.trans_eq ?_⟩
  rw [show (16:ℝ)^n = ((4:ℝ)^n)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num]
  field_simp

theorem kuperberg_delta (b : IV m) (rank : ∃ f, (rows (realRows A) f).det ≠ 0)
    (minors : ∀ f, |(rows (realRows A) f).det| ≤ D)
    (hk : 0 < κ) (lower : Kuperberg n κ)
    (upper : UpperProduct n κ) (rowVol : BodyVolume n κ) :
    (vertices A b).ncard ≤ {x | irred A b x}.ncard ∧
    ({x | irred A b x}.ncard : ℝ) ≤ 4^n*((2*n).choose n:ℝ)^2*g n*D/κ := by
  have hc : 0 < ((2*n).choose n:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : n ≤ 2*n)
  obtain ⟨hv,h⟩ := sharp_delta b rank minors (by positivity) lower upper rowVol
  refine ⟨hv,h.trans_eq ?_⟩
  rw [show (16:ℝ)^n = (2^n:ℝ)^2 * 4^n by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]; norm_num]
  field_simp

#print axioms mahler_delta
#print axioms kuperberg_delta
end Radial
