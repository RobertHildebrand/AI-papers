import UnitBody
open MeasureTheory Delta Set Matrix
open scoped Pointwise
noncomputable section
namespace Radial
variable {n m : ℕ} {A : Fin m → IV n} {b : IV m} {x : IV n}

def tile (A : Fin m → IV n) (b : IV m) (x : IV n) (a : V n) (y : IV n) :=
  (fun t => -(castV y + a) + t) ⁻¹' ((1/2:ℝ) • unit A b x)

lemma tile_mem {a w : V n} {y : IV n} (h : w ∈ tile A b x a y) :
    ∃ v ∈ unit A b x, w = castV y + a + (1/2:ℝ) • v := by
  obtain ⟨v,hv,he⟩ := h
  change (1/2:ℝ) • v = -(castV y + a) + w at he
  exact ⟨v,hv,by rw [he,add_neg_cancel_left]⟩

theorem tile_disjoint (hx : irred A b x) (a : V n) (G : Finset (IV n)) :
    (↑G : Set (IV n)).PairwiseDisjoint (tile A b x a) := by
  intro y _ z _ ne
  apply Set.disjoint_left.mpr
  intro w hy hz
  obtain ⟨v,hv,ev⟩ := tile_mem hy
  obtain ⟨u,hu,eu⟩ := tile_mem hz
  have mem := unit_cv A b x hu (unit_neg hv) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have E : castV (y-z) = (1/2:ℝ) • u + (1/2:ℝ) • (-v) := by
    rw [castsub,smul_neg]
    have t := ev.symm.trans eu
    exact sub_eq_iff_eq_add.mpr (by
      calc
        _ = (castV y + a + (1/2:ℝ) • v) - a - (1/2:ℝ) • v := by abel
        _ = _ := by rw [t]; abel)
  exact ne (sub_eq_zero.mp (unit_free hx (E.symm ▸ mem)))

theorem tile_volume (hx : irred A b x) (a : V n) (G : Finset (IV n)) :
    volume.real (⋃ y ∈ G, tile A b x a y) =
      G.card * ((1/2:ℝ)^n * volume.real (unit A b x)) := by
  have M (y : IV n) : MeasurableSet (tile A b x a y) := by
    apply MeasurableSet.preimage _ (measurable_const.add measurable_id)
    exact ((unit_open A b x).smul₀ (by norm_num : (1/2:ℝ) ≠ 0)).measurableSet
  have eq (y : IV n) : volume (tile A b x a y) =
      ENNReal.ofReal ((1/2:ℝ)^n) * volume (unit A b x) := by
    unfold tile
    rw [measure_preimage_add,Measure.addHaar_smul_of_nonneg _ (by norm_num : (0:ℝ) ≤ 1/2)]
    simp [V]
  have finite (y : IV n) : volume (tile A b x a y) ≠ ⊤ := by
    rw [eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((unit_volume hx).trans_lt (by finiteness)).ne
  rw [measureReal_biUnion_finset (tile_disjoint hx a G) (fun y _ => M y) (fun y _ => finite y)]
  simp only [Measure.real_def,eq,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (by positivity : (0:ℝ) ≤ (1/2:ℝ)^n),Finset.sum_const,nsmul_eq_mul]
#print axioms tile_disjoint
#print axioms tile_volume
end Radial
