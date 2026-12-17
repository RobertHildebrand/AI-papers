import Lens
open MeasureTheory Delta Set Matrix
open scoped Pointwise Topology
noncomputable section
namespace Radial
variable {n m : ℕ} {A : Fin m → IV n} {b : IV m} {K : Set (V n)} {κ : ℝ}

def volU (A : Fin m → IV n) (b : IV m) (x : IV n) :=
  volume.real (unit A b x)

theorem positive_lens {c : V n} {x : IV n} (h : 0 < weight A b (volU A b) c x) :
    c ∈ body A b x ∧ 0 < volume.real (lens (body A b x) c) := by
  have compact : IsCompact (body A b x) :=
    ((finite_range (nr A b x)).insert 0).isCompact_convexHull ℝ
  unfold weight at h
  have pos := pos_of_mul_pos_right h (show 0 ≤ volU A b x from measureReal_nonneg)
  exact ⟨center_mem (convex_convexHull ℝ _) pos.ne',(lens_volume compact c) ▸ pos⟩

theorem geometric_pack (cv : Convex ℝ K) (h0 : K ∈ 𝓝 0)
    (ha : ∀ i, realRows A i ∈ K) (upper : UpperProduct n κ)
    (c : V n) (G : Finset (IV n)) (z : ℝ)
    (good : ∀ y ∈ G, irred A b y ∧ 0 < weight A b (volU A b) c y ∧ z ≤ height A b K c y)
    (x : IV n) (hx : x ∈ G) :
    (G.card : ℝ) * weight A b (volU A b) c x ≤
      (3-2*clip K c+2*(height A b K c x-z))^n * κ^2 := by
  obtain ⟨irr,hw,hz⟩ := good x hx
  obtain ⟨hc,hv⟩ := positive_lens hw
  obtain ⟨u,hu,hs⟩ := support cv h0 c
  have clipEq : clip K c = c ⬝ᵥ u := by
    rw [hu,clip,min_eq_left (gauge_le_one_of_mem (inside_body cv h0 ha irr.1 hc))]
  have compact : IsCompact (body A b x) :=
    ((finite_range (nr A b x)).insert 0).isCompact_convexHull ℝ
  let S := lens (body A b x) c
  have sym : ∀ d ∈ S, -d ∈ S := by
    intro d hd
    exact ⟨by simpa [sub_eq_add_neg] using hd.2,by simpa using hd.1⟩
  obtain ⟨hf,prod⟩ := upper S (lens_compact compact c)
    (lens_convex (convex_convexHull ℝ _) c) sym hv
  let R := 3/2-clip K c+height A b K c x-z
  have pos : 0 < R := by
    unfold R; linarith [show clip K c ≤ 1 from min_le_right _ _]
  have inclusion := fit irr (fun i => hs _ (ha i)) K clipEq G
    (fun y hy => ⟨(good y hy).1.1,(good y hy).2.2⟩) hz
  have scale : volume (R • dualSet S) = ENNReal.ofReal (R^n)*volume (dualSet S) := by
    rw [Measure.addHaar_smul_of_nonneg _ pos.le]
    simp [V]
  have finite : volume (R • dualSet S) ≠ ⊤ := by
    rw [scale]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have bound := measureReal_mono inclusion finite
  rw [tile_volume irr] at bound
  have vol : volume.real (R • dualSet S) = R^n*volume.real (dualSet S) := by
    rw [Measure.real_def,scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg pos.le _)]
    rfl
  rw [vol] at bound
  have E : 3-2*clip K c+2*(height A b K c x-z) = 2*R := by unfold R; ring
  rw [E,mul_pow,weight,lens_volume compact]
  change (G.card:ℝ) * (volU A b x * volume.real S) ≤ _
  calc
    _ = 2^n * volume.real S * (G.card * ((1/2:ℝ)^n * volume.real (unit A b x))) := by
      unfold volU
      rw [div_pow,one_pow]
      field_simp
    _ ≤ 2^n * volume.real S * (R^n*volume.real (dualSet S)) :=
      mul_le_mul_of_nonneg_left bound (mul_nonneg (by positivity) measureReal_nonneg)
    _ = 2^n * R^n * (volume.real S * volume.real (dualSet S)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left prod (by positivity)
#print axioms positive_lens
#print axioms geometric_pack
end Radial
