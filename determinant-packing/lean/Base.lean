import Imports
noncomputable section
open Matrix Set MeasureTheory
namespace Delta
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n m : ℕ}
def rows (a : Fin m → V n) (f : Fin n → Fin m) : Sq n := Matrix.of fun j => a (f j)
def Best (a : Fin m → V n) (B : Sq n) : Prop :=
  B.det ≠ 0 ∧ ∀ f, |(rows a f).det| ≤ |B.det|
def oneNorm (v : V n) := ∑ i, |v i|

lemma getBest {a : Fin m → V n} (g : Fin n → Fin m) (hg : (rows a g).det ≠ 0) :
    ∃ f, Best a (rows a f) := by
  obtain ⟨f,_,hf⟩ := Finset.exists_max_image Finset.univ
    (fun f => |(rows a f).det|) ⟨g, Finset.mem_univ g⟩
  exact ⟨f, (abs_pos.mp ((abs_pos.mpr hg).trans_le (hf g (Finset.mem_univ _)))),
    fun f' => hf f' (Finset.mem_univ _)⟩

lemma coeff {a : Fin m → V n} {f : Fin n → Fin m} (hb : Best a (rows a f)) (i : Fin m) :
    ∃ v : V n, v ᵥ* (rows a f) = a i ∧ ∀ j, |v j| ≤ 1 := by
  let B := rows a f
  let v := a i ᵥ* B⁻¹
  have he : v ᵥ* B = a i := by
    dsimp [v]
    rw [vecMul_vecMul, nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hb.1), vecMul_one]
  refine ⟨v,he,fun j => ?_⟩
  have ht : rows a (Function.update f j i) = B.updateRow j (a i) := by
    ext k l
    rw [Matrix.updateRow_apply]
    by_cases h : k = j <;> simp [rows, B,Function.update,h]
  have h := hb.2 (Function.update f j i)
  rw [ht, ← he, vecMul_eq_sum, det_updateRow_sum, smul_eq_mul, abs_mul] at h
  exact (mul_le_mul_iff_left₀ (abs_pos.mpr hb.1)).mp (by simpa [B] using h)

lemma normRow {a : Fin m → V n} {f : Fin n → Fin m} (hb : Best a (rows a f))
    (i : Fin m) (u : V n) : |a i ⬝ᵥ u| ≤ oneNorm (rows a f *ᵥ u) := by
  obtain ⟨v, hv, hc⟩ := coeff hb i
  rw [← hv, ← dotProduct_mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc j)

def box (B : Sq n) (l u : ℝ) := B.toLin' '' Icc (fun _ => l) (fun _ => u)
lemma compactBox (B : Sq n) (l u : ℝ) : IsCompact (box B l u) :=
  isCompact_Icc.image B.toLin'.continuous_of_finiteDimensional
lemma volBox (B : Sq n) (l u : ℝ) (h : l ≤ u) :
    volume.real (box B l u) = |B.det| * (u-l)^n := by
  rw [Measure.real,box,Measure.addHaar_image_linearMap,LinearMap.det_toLin',
    Real.volume_Icc_pi]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

abbrev IV (n : ℕ) := Fin n → ℤ
def castV (x : IV n) : V n := fun i => x i
def cubeRad (n : ℕ) : ℝ := 1/(2*(n:ℝ)+2)
lemma mink (B : Sq n) (hne : B.det ≠ 0)
    (h : ∀ u : IV n, oneNorm (B *ᵥ castV u) < 1 → u = 0) :
    (cubeRad n)^n ≤ |B.det| := by
  let r := cubeRad n
  have hr : 0 < r := by unfold r cubeRad; positivity
  let s := box B⁻¹ (-r) r
  let e := Pi.basisFun ℝ (Fin n)
  have he : volume (ZSpan.fundamentalDomain e) = 1 := by
    have hi : Matrix.of e = (1 : Sq n) := by
      ext i j
      simp [e, Matrix.one_apply, Pi.single_apply,eq_comm]
    rw [ZSpan.volume_fundamentalDomain, hi]
    simp
  have sym : ∀ x ∈ s, -x ∈ s := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨-v,⟨fun i => neg_le_neg (hv.2 i),fun i => neg_le.mp (hv.1 i)⟩,map_neg _ _⟩
  have cv : Convex ℝ s := (convex_Icc _ _).linear_image _
  have hm : volume s ≤ volume (ZSpan.fundamentalDomain e) * 2 ^ Module.finrank ℝ (V n) := by
    by_contra! ht
    let : Countable ↥(Submodule.span ℤ (range ⇑e)).toAddSubgroup :=
      inferInstanceAs (Countable ↥(Submodule.span ℤ (range ⇑e)))
    obtain ⟨x,hx,hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' e volume) sym cv ht
    have hx' : (x.val : V n) ∈ Submodule.span ℤ (range ⇑e) := x.property
    rw [Module.Basis.mem_span_iff_repr_mem] at hx'
    choose u hu using hx'
    have hux : castV u = x.val := by
      ext i
      simpa [e,castV] using hu i
    apply hx
    apply Subtype.ext
    change x.val = (0 : V n)
    suffices u = 0 by rw [← hux,this]; ext; simp [castV]
    apply h
    rw [hux]
    obtain ⟨v,hv,hvx⟩ := hxs
    rw [← hvx,Matrix.toLin'_apply,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne),
      one_mulVec]
    have hl : oneNorm v ≤ ∑ _i : Fin n, r :=
      Finset.sum_le_sum fun i _ => abs_le.mpr ⟨hv.1 i,hv.2 i⟩
    apply hl.trans_lt
    simp [r,cubeRad]
    field_simp
    linarith
  rw [he,one_mul,Module.finrank_pi,Fintype.card_fin] at hm
  have hv := ENNReal.toReal_mono (by finiteness) hm
  change volume.real (box B⁻¹ (-r) r) ≤ _ at hv
  rw [volBox _ _ _ (by linarith),det_nonsing_inv, Ring.inverse_eq_inv,abs_inv,
    show r - -r = r * 2 by ring, mul_pow] at hv
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hv
  have hh : 1 / |B.det| * r^n ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<2^n by positivity)).mp
    simpa [one_div,mul_assoc] using hv
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (abs_pos.mpr hne),one_mul] at hh
  exact hh
end Delta
