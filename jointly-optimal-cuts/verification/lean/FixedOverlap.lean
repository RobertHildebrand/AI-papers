import Multipliers
import GeometricOverlap
open MeasureTheory
namespace JointCuts
noncomputable section
set_option maxHeartbeats 1000000

/-- All multipliers in a common ambient dimension d = q-1. -/
def cyclicRow (d j : ℕ) (i : Fin d) : ℝ :=
  rampAt (d+1-j) (j-1) (((↑j : ZMod (d+1)) * residue i).val)

theorem cyclicRow_eq (n r : ℕ) :
    cyclicRow (n+r) (r+1) = multiplierCut n r := by
  funext i
  unfold cyclicRow multiplierCut
  rw [show n+r+1-(r+1) = n by omega, Nat.add_sub_cancel]

theorem cyclicRow_pos (d j : ℕ) (hj : 0 < j) (hd : j ≤ d) [Fact (d+1).Prime] :
    ∀ i, 0 < cyclicRow d j i := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨n,hn⟩ : ∃ n, d = n+r := ⟨d-r,by omega⟩
  subst d
  rw [cyclicRow_eq]
  exact (multiplier_product n r (by omega)).1

theorem cyclicRow_initial {d j : ℕ} (i : Fin d) (h : j*(i.val+1) ≤ d+1-j)
    (hj : 0 < j) :
    cyclicRow d j i = (j:ℝ) * (i.val+1 : ℝ) / (↑(d+1-j) : ℝ) := by
  unfold cyclicRow residue
  rw [← Nat.cast_mul,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),rampAt,ite_eq_left h]
  push_cast
  rfl

theorem factor_from_cross {a b j k : ℝ} (ha : 0 < a) (hb : 0 < b) (hj : 0 < j)
    (hjk : j ≤ k) (hc : k*a ≤ j*b) :
    2*Real.sqrt (a*b)/(a+b) ≤ 2*Real.sqrt (j*k)/(j+k) := by
  have hk := lt_of_lt_of_le hj hjk
  have h' : j*a ≤ k*b :=
    (mul_le_mul_of_nonneg_right hjk ha.le).trans
      (hc.trans (mul_le_mul_of_nonneg_right hjk hb.le))
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h')]

/-- Explicit fixed-multiplier intersection estimate. -/
theorem fixed_multiplier_overlap (d j k : ℕ) (hj : 0 < j) (hjk : j < k)
    (hk : k ≤ d) [Fact (d+1).Prime] :
    volume.real (cutRegion (cyclicRow d j) ∩ cutRegion (cyclicRow d k)) ≤
      Real.sqrt (volume.real (cutRegion (cyclicRow d j)) *
        volume.real (cutRegion (cyclicRow d k))) *
        (2*Real.sqrt ((j:ℝ)*k)/(j+k))^((d+1-k)/k) := by
  let m := (d+1-k)/k
  have hm : m ≤ d := (Nat.div_le_self _ _).trans (by omega)
  let T := Finset.univ.map (Fin.castLEEmb hm)
  have hcard : T.card = m := by simp [T]
  have ha := cyclicRow_pos d j hj (by omega)
  have hb := cyclicRow_pos d k (by omega) hk
  change _ ≤ _ * _ ^ m
  rw [← hcard]
  apply geometric_overlap _ _ ha hb
  intro i hi
  obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hi
  let i := Fin.castLEEmb hm l
  have hlow : i.val+1 ≤ (d+1-k)/k := l.isLt
  have he : k*(i.val+1) ≤ d+1-k := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega)).mp hlow
  have he' : j*(i.val+1) ≤ d+1-j :=
    (Nat.mul_le_mul_right _ hjk.le).trans (he.trans (by omega))
  apply factor_from_cross (ha i) (hb i) (by exact_mod_cast hj) (by exact_mod_cast hjk.le)
  rw [cyclicRow_initial i he' hj,cyclicRow_initial i he (by omega),← mul_div_assoc,
    ← mul_div_assoc,mul_left_comm]
  exact div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast (show 0 < d+1-k by omega))
    (by exact_mod_cast (show d+1-k ≤ d+1-j by omega))
end
end JointCuts
