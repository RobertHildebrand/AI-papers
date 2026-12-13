import Merge
import End
open Set Filter Topology
noncomputable section
namespace Slope
def integers : AddSubgroup ℝ where
  carrier := {x | ∃ z : ℤ, x = (z : ℝ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩; exact ⟨m+n,by simp⟩
  neg_mem' := by rintro _ ⟨m,rfl⟩; exact ⟨-m,by simp⟩

def gmi (b x : ℝ) : ℝ := min (Int.fract x / b) ((1 - Int.fract x)/(1-b))
variable {b : ℝ} (p : 0 < b) (q : b < 1)
include p q
theorem leftG {x : ℝ} (a : 0 ≤ x) (h : x ≤ b) : gmi b x = x/b := by
  unfold gmi
  rw [Int.fract_eq_self.mpr ⟨a,h.trans_lt q⟩,min_eq_left]
  rw [div_le_div_iff₀ p (sub_pos.mpr q)]
  linarith
theorem rightG {x : ℝ} (a : b ≤ x) (h : x ≤ 1) : gmi b x = (1-x)/(1-b) := by
  rcases h.eq_or_lt with e|e
  · subst x; simp [gmi,q.le]
  unfold gmi
  rw [Int.fract_eq_self.mpr ⟨p.le.trans a,e⟩,min_eq_right]
  rw [div_le_div_iff₀ (sub_pos.mpr q) p]
  linarith
omit p q in
theorem gper (b x : ℝ) (m : ℤ) : gmi b (x+m) = gmi b x := by simp [gmi]
omit p q in
theorem fracG (b x : ℝ) : gmi b (Int.fract x) = gmi b x := by simp [gmi]

theorem gmiLaws : Laws integers b (gmi b) := by
  have d := sub_pos.mpr q
  have plus (x : ℝ) (a : 0 ≤ x) : gmi b x ≤ x/b := by
    have h : (0:ℝ) ≤ ↑⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr a
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_right
      (by linarith [Int.self_sub_fract x]) p.le)
  have minus (x : ℝ) (a : x ≤ 0) : gmi b x ≤ -x/(1-b) := by
    rcases a.eq_or_lt with e|e
    · simp [e,gmi]
    have h : (↑⌊x⌋ : ℝ) ≤ -1 := by
      have hn : ⌊x⌋ < 0 := Int.floor_lt.mpr (by simpa using e)
      exact_mod_cast (show ⌊x⌋ ≤ -1 by omega)
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (by linarith [Int.self_sub_fract x]) d.le)
  have rep (x : ℝ) : ∃ z : ℤ, x - z ≤ b*gmi b x ∧ -(x-z) ≤ (1-b)*gmi b x := by
    have a := Int.fract_nonneg x
    have h := Int.fract_lt_one x
    have e := Int.self_sub_fract x
    rw [← fracG b x]
    rcases le_total (Int.fract x) b with l|l
    · rw [leftG p q a l,mul_div_cancel₀ _ p.ne']
      refine ⟨⌊x⌋,by linarith,?_⟩
      exact le_trans (by linarith : -(x-↑⌊x⌋) ≤ 0) (mul_nonneg d.le (div_nonneg a p.le))
    · rw [rightG p q l h.le,mul_div_cancel₀ _ d.ne']
      refine ⟨⌊x⌋+1,?_,?_⟩ <;> rw [Int.cast_add,Int.cast_one]
      · exact le_trans (by linarith : x-(↑⌊x⌋+1) ≤ 0)
          (mul_nonneg p.le (div_nonneg (by linarith) d.le))
      · linarith
  constructor
  · intro x; exact le_min (div_nonneg (Int.fract_nonneg x) p.le)
      (div_nonneg (sub_nonneg.mpr (Int.fract_lt_one x).le) d.le)
  · rw [leftG p q le_rfl p.le,zero_div]
  · rintro x _ ⟨m,rfl⟩; exact gper _ _ _
  · intro x y
    obtain ⟨m,hm,km⟩ := rep x
    obtain ⟨n,hn,kn⟩ := rep y
    let t := x+y-↑(m+n : ℤ)
    have et : t = x-↑m + (y-↑n) := by unfold t; rw [Int.cast_add]; ring
    rw [show gmi b (x+y) = gmi b t by unfold t gmi; rw [Int.fract_sub_intCast]]
    rcases le_total 0 t with a|a
    · exact (plus _ a).trans ((div_le_iff₀ p).mpr (by linarith))
    · exact (minus _ a).trans ((div_le_iff₀ d).mpr (by linarith))
  · intro x
    have a := Int.fract_nonneg x
    have h := Int.fract_lt_one x
    rw [← fracG b x,show b-x = b-Int.fract x + ↑(-⌊x⌋) by
      rw [Int.cast_neg]; linarith [Int.self_sub_fract x],gper]
    rcases le_total (Int.fract x) b with l|l
    · rw [leftG p q a l,leftG p q (by linarith) (by linarith),← add_div]
      field_simp; ring
    · rw [← gper b (b-Int.fract x) 1,Int.cast_one,rightG p q l h.le,
        rightG p q (by linarith) (by linarith),← add_div]
      field_simp; ring
end Slope
