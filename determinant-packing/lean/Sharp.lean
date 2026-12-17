import Reflected
import Boundary
import HullDet
open MeasureTheory Delta Set Matrix
open scoped Topology
noncomputable section
namespace Radial
variable {n m : ℕ} {A : Fin m → IV n} {b : IV m} {M κ D : ℝ}

theorem local_product (rank : ∃ f, (rows (realRows A) f).det ≠ 0)
    (lower : LowerProduct n M)
    {x : IV n} (hx : irred A b x) :
    0 ≤ volU A b x ∧ volU A b x ≤ 2^n ∧
    M ≤ 2^n*volU A b x*volume.real (body A b x) := by
  obtain ⟨f,hf⟩ := rank
  obtain ⟨j,hj⟩ := getBest f hf
  obtain ⟨k,hk⟩ := localBest hj hx.1
  let a := nr A b x
  have h := lower (signed a) (signed_compact a) (signed_cv a) (signed_symm a)
    (signed_nhds a ⟨k,hk.1⟩)
  rw [dual_volume,signed_dual] at h
  refine ⟨measureReal_nonneg,?_,?_⟩
  · have hh := ENNReal.toReal_mono (by finiteness) (unit_volume hx)
    simpa [volU,Measure.real_def,ENNReal.toReal_pow] using hh
  · have h' := mul_le_mul_of_nonneg_right (signed_reflection a ⟨k,hk.1⟩)
      (show 0 ≤ volU A b x from measureReal_nonneg)
    exact (h.trans h').trans_eq (mul_right_comm _ _ _)

theorem geometric_count (b : IV m) (rank : ∃ f, (rows (realRows A) f).det ≠ 0)
    (hm : 0 < M) (lower : LowerProduct n M)
    (upper : UpperProduct n κ) :
    (vertices A b).ncard ≤ {x | irred A b x}.ncard ∧
    ({x | irred A b x}.ncard : ℝ) ≤ volume.real (signed (realRows A)) * g n * κ^2 / (M^2/16^n) := by
  let a := realRows A
  have cv := signed_cv a
  have h0 := signed_nhds a rank
  exact packed_count (signed a) (volU A b) (height A b (signed a)) M κ rank
    (signed_compact a) cv h0 hm (fun _ hx => inside_body cv h0 (row_mem a) hx.1)
    (fun _ hx => local_product rank lower hx)
    (fun _ _ hx hw => height_bounds cv h0 (row_mem a) hx.1 (positive_lens hw).1)
    (fun c G z _ => geometric_pack cv h0 (row_mem a) upper c G z)

theorem sharp_delta (b : IV m) (rank : ∃ f, (rows (realRows A) f).det ≠ 0)
    (minors : ∀ f, |(rows (realRows A) f).det| ≤ D)
    (hm : 0 < M) (lower : LowerProduct n M)
    (upper : UpperProduct n κ) (rowVol : BodyVolume n κ) :
    (vertices A b).ncard ≤ {x | irred A b x}.ncard ∧
    ({x | irred A b x}.ncard : ℝ) ≤ κ*D * g n * κ^2 / (M^2/16^n) := by
  obtain ⟨hv,h⟩ := geometric_count b rank hm lower upper
  obtain ⟨f,hf⟩ := rank
  have hg : 0 ≤ g n := by
    unfold g coeffG
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hd := (abs_nonneg _).trans (minors f)
  let a := realRows A
  have hr := rowVol (signed a) (signed_compact a) (signed_cv a) (signed_symm a)
    (signed_nhds a ⟨f,hf⟩) D hd (signed_det a hd minors)
  exact ⟨hv,h.trans (by gcongr)⟩

#print axioms local_product
#print axioms geometric_count
#print axioms sharp_delta
end Radial
