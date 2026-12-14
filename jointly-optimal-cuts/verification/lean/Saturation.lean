import GroupOpt

open MeasureTheory Set
namespace JointCuts

variable {d k : ℕ}

/-- Separating a row from the selected hull gives a strictly positive point
that violates that row strictly and satisfies all selected cuts strictly. -/
theorem positive_separation (a : Fin d → ℝ) (B : Fin k → Fin d → ℝ)
    (ha : ∀ j, 0 < a j) (hs : ∀ i, ∑ j, B i j = ∑ j, a j)
    (hn : a ∉ convexHull ℝ (range B)) :
    ∃ z : Fin d → ℝ, (∀ j, 0 < z j) ∧ (∑ j, a j*z j) < 1 ∧
      ∀ i, 1 < ∑ j, B i j*z j := by
  obtain ⟨f,t,hf,hB⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((finite_range B).isClosed_convexHull ℝ) hn
  let w := fun j : Fin d => f (Pi.single j 1)
  have dot (x : Fin d → ℝ) : ∑ j, x j*w j = f x := by
    have eq : ∑ j, x j • (Pi.single j 1 : Fin d → ℝ) = x := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
    calc
      _ = f (∑ j, x j • (Pi.single j 1 : Fin d → ℝ)) := by simp [map_sum, w]
      _ = f x := congrArg f eq
  let c := 1 + ∑ j, |w j|
  have hp (j) : 0 < w j + c := by
    have h : |w j| ≤ ∑ i, |w i| := Finset.single_le_sum (fun i _ => abs_nonneg (w i)) (Finset.mem_univ j)
    unfold c; linarith [neg_le_abs (w j)]
  have shift (x : Fin d → ℝ) : ∑ j, x j*(w j+c) = f x + (∑ j, x j)*c := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, dot]
  let D := t + (∑ j, a j)*c
  have hd : 0 < D := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => (mul_pos (ha j) (hp j)).le)
    rw [shift] at h
    unfold D; linarith
  refine ⟨fun j => (w j+c)/D, fun j => div_pos (hp j) hd, ?_, ?_⟩
  · simp only [← mul_div_assoc, ← Finset.sum_div, div_lt_one hd, shift]
    exact add_lt_add_of_lt_of_le hf le_rfl
  · intro i
    simp only [← mul_div_assoc, ← Finset.sum_div, one_lt_div hd, shift, hs i]
    exact add_lt_add_of_lt_of_le (hB _ (subset_convexHull ℝ _ (mem_range_self i))) le_rfl

/-- A new equal-sum row gives positive additional Lebesgue volume exactly
when it is outside the convex hull of the existing rows. -/
theorem gain_iff_outside_hull (a : Fin d → ℝ) (B : Fin k → Fin d → ℝ)
    (ha : ∀ j, 0 < a j) (hs : ∀ i, ∑ j, B i j = ∑ j, a j) :
    0 < volume (cutRegion a \ ⋃ i, cutRegion (B i)) ↔ a ∉ convexHull ℝ (range B) := by
  constructor
  · intro h hm
    obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero h.ne'
    have hB : range B ⊆ {x : Fin d → ℝ | 1 < ∑ j, x j*z j} := by
      rintro _ ⟨i,rfl⟩
      exact lt_of_not_ge fun hle => hz.2 (mem_iUnion.mpr ⟨i,hz.1.1,hle⟩)
    have hc : Convex ℝ {x : Fin d → ℝ | 1 < ∑ j, x j*z j} := by
      intro x hx y hy r s hr ht he
      change 1 < ∑ j, (r*x j+s*y j)*z j
      change 1 < ∑ j, x j*z j at hx
      change 1 < ∑ j, y j*z j at hy
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rcases hr.eq_or_lt with h0|hp
      · simpa [← h0,show s = 1 by linarith] using hy
      linarith [mul_lt_mul_of_pos_left hx hp, mul_le_mul_of_nonneg_left hy.le ht]
    exact (not_lt_of_ge hz.1.2) (convexHull_min hB hc hm)
  · intro h
    obtain ⟨z,hp,hl,hu⟩ := positive_separation a B ha hs h
    let U := {x : Fin d → ℝ | ∀ j, 0 < x j} ∩ {x | (∑ j, a j*x j) < 1} ∩
      {x | ∀ i, 1 < ∑ j, B i j*x j}
    have ho : IsOpen U := by
      unfold U
      simp only [Set.ofPred_forall]
      refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
      · exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
      · exact isOpen_lt (by fun_prop) continuous_const
      · apply isOpen_iInter_of_finite
        intro i
        exact isOpen_lt continuous_const (by fun_prop)
    apply (ho.measure_pos volume ⟨z,⟨hp,hl⟩,hu⟩).trans_le
    apply measure_mono
    intro x hx
    refine ⟨⟨fun j => (hx.1.1 j).le,hx.1.2.le⟩,?_⟩
    intro hmem
    obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
    exact (hx.2 i).not_ge hi.2


/-- The zero coordinate contributes nothing to the symmetry sum. -/
theorem group_row_sum {b : ZMod (d+1)} {a : Fin d → ℝ} (ha : a ∈ groupCuts b) :
    ∑ i, a i = (↑(d+1 : ℕ) : ℝ)/2 := by
  obtain ⟨p,hp,rfl⟩ := ha
  have h := minimal_symmetry_sum p b hp.2
  rw [ZMod.card, ← Equiv.sum_comp (ZMod.finEquiv (d+1)).toEquiv p, Fin.sum_univ_succ] at h
  have he (i : Fin d) : (ZMod.finEquiv (d+1)).toEquiv i.succ = residue i := by
    apply ZMod.val_injective
    rw [residue, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
    rfl
  have hz : (ZMod.finEquiv (d+1)).toEquiv 0 = 0 := rfl
  simp only [he, hz, show p 0 = 0 from hp.1.1.1, zero_add] at h
  exact h

theorem group_gain_iff [Fact (d+1).Prime] {b : ZMod (d+1)} (hb : b ≠ 0)
    {a : Fin d → ℝ} {B : Fin k → Fin d → ℝ} (ha : a ∈ groupCuts b)
    (hB : ∀ i, B i ∈ groupCuts b) :
    0 < volume (cutRegion a \ ⋃ i, cutRegion (B i)) ↔ a ∉ convexHull ℝ (range B) :=
  gain_iff_outside_hull a B (groupCuts_positive b hb a ha)
    (fun i => (group_row_sum (hB i)).trans (group_row_sum ha).symm)

theorem groupCuts_convex (b : ZMod (d+1)) : Convex ℝ (groupCuts b) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ r s hr hs hrs
  refine ⟨r • p + s • q, ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,rfl⟩
  · simp [show p 0 = 0 from hp.1.1.1, show q 0 = 0 from hq.1.1.1]
  · intro x
    exact add_nonneg (mul_nonneg hr (hp.1.1.2 x)) (mul_nonneg hs (hq.1.1.2 x))
  · intro x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hp.1.2 x y) hr, mul_le_mul_of_nonneg_left (hq.1.2 x y) hs]
  · intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [congrArg (fun t : ℝ => r*t) (hp.2 x), congrArg (fun t : ℝ => s*t) (hq.2 x)]

/-- A finite collection is saturated precisely when it contains every extreme row. -/
theorem group_saturation_iff [Fact (d+1).Prime] {b : ZMod (d+1)} (hb : b ≠ 0)
    (B : Fin k → Fin d → ℝ) (hB : ∀ i, B i ∈ groupCuts b) :
    (∀ a ∈ groupCuts b, volume (cutRegion a \ ⋃ i, cutRegion (B i)) = 0) ↔
    extremePoints ℝ (groupCuts b) ⊆ range B := by
  have hc := groupCuts_convex b
  constructor
  · intro h x hx
    by_contra hn
    have sub : range B ⊆ groupCuts b \ {x} := by
      rintro _ ⟨i,rfl⟩
      exact ⟨hB i, fun he => hn ⟨i,he⟩⟩
    have hout := (hc.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2
    have gain := (group_gain_iff hb hx.1 hB).mpr (fun hm => hout (convexHull_mono sub hm))
    exact gain.ne' (h x hx.1)
  · intro h a ha
    have sub : groupCuts b ⊆ convexHull ℝ (range B) := by
      have ht := closure_minimal (convexHull_mono (𝕜 := ℝ) h)
        ((finite_range B).isClosed_convexHull ℝ)
      rwa [closure_convexHull_extremePoints (groupCuts_compact b) hc] at ht
    by_contra hn
    exact (group_gain_iff hb ha hB).mp (pos_of_ne_zero hn) (sub ha)


theorem group_union_finite [Fact (d+1).Prime] {b : ZMod (d+1)} (hb : b ≠ 0)
    {B : Fin k → Fin d → ℝ} (hB : ∀ i, B i ∈ groupCuts b) :
    volume (⋃ i, cutRegion (B i)) ≠ ⊤ := by
  have hd : 0 < d := by have := (Fact.out : (d+1).Prime).two_le; omega
  have hf (i) : volume (cutRegion (B i)) ≠ ⊤ := by
    have hi := groupCuts_positive b hb (B i) (hB i)
    let _ : NeZero d := ⟨hd.ne'⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (B i) Finset.univ_nonempty
    exact cutRegion_finite _ _ _ (hi j) (fun l => hj l (Finset.mem_univ l))
  simpa [selectedUnion] using selectedUnion_finite volume _ hf Finset.univ

/-- Once one selection contains all extreme rows, the same criterion
characterizes equality for competitors of any size. -/
theorem saturated_optimum {m : ℕ} [Fact (d+1).Prime] {b : ZMod (d+1)} (hb : b ≠ 0)
    (C : Fin m → Fin d → ℝ) (hC : ∀ i, C i ∈ groupCuts b)
    (he : extremePoints ℝ (groupCuts b) ⊆ range C)
    (B : Fin k → Fin d → ℝ) (hB : ∀ i, B i ∈ groupCuts b) :
    unionScore B ≤ unionScore C ∧
    (unionScore B = unionScore C ↔ extremePoints ℝ (groupCuts b) ⊆ range B) := by
  let X := ⋃ i, cutRegion (B i)
  let Y := ⋃ i, cutRegion (C i)
  have fx : volume X ≠ ⊤ := group_union_finite hb hB
  have fy : volume Y ≠ ⊤ := group_union_finite hb hC
  have mx : MeasurableSet X := MeasurableSet.iUnion (fun i => cutRegion_measurable _ _)
  have my : MeasurableSet Y := MeasurableSet.iUnion (fun i => cutRegion_measurable _ _)
  have hx : volume (X \ Y) = 0 := by
    unfold X
    rw [iUnion_sdiff]
    exact measure_iUnion_null (fun i => (group_saturation_iff hb C hC).mpr he _ (hB i))
  have eq : volume.real (X ∪ Y) = volume.real Y := by
    apply sub_eq_zero.mp
    rw [← measureReal_sdiff' my fx fy, measureReal_def, hx, ENNReal.toReal_zero]
  change volume.real X ≤ volume.real Y ∧ (volume.real X = volume.real Y ↔ _)
  have diff := measureReal_sdiff' (μ := volume) mx fy fx
  rw [union_comm, eq] at diff
  refine ⟨sub_nonneg.mp (by rw [← diff]; exact measureReal_nonneg), ?_, ?_⟩
  · intro h
    have hy : volume (Y \ X) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top_of_subset sdiff_subset fy)).mp
        (diff.trans (sub_eq_zero.mpr h.symm))
    have sub : range C ⊆ convexHull ℝ (range B) := by
      rintro _ ⟨i,rfl⟩
      by_contra hn
      exact ((group_gain_iff hb (hC i) hB).mpr hn).ne'
        (measure_mono_null (sdiff_subset_sdiff_left (subset_iUnion (fun j => cutRegion (C j)) i)) hy)
    intro x hx'
    by_contra hn
    have ht : range B ⊆ groupCuts b \ {x} := by
      rintro _ ⟨i,rfl⟩
      exact ⟨hB i, fun h => hn ⟨i,h⟩⟩
    exact ((groupCuts_convex b).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx').2
      (convexHull_mono ht (sub (he hx')))
  · intro h
    have hy : volume (Y \ X) = 0 := by
      unfold Y
      rw [iUnion_sdiff]
      exact measure_iUnion_null (fun i => (group_saturation_iff hb B hB).mpr h _ (hC i))
    rw [measureReal_def,hy,ENNReal.toReal_zero] at diff
    exact (sub_eq_zero.mp diff.symm).symm

end JointCuts
