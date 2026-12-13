import Gmi
open Set Topology Filter
noncomputable section
namespace Slope
variable {b : ℝ} (p : 0 < b) (q : b < 1)
include p q
theorem gmiFacet : Facet integers b (gmi b) := by
  let C := fun i : ℤ × Bool =>
    if i.2 then Icc (i.1:ℝ) (i.1+b) else Icc (i.1+b) ((i.1:ℝ)+1)
  let a : ℝ →ₗ[ℝ] ℝ := LinearMap.toSpanSingleton ℝ ℝ (1/b)
  let d : ℝ →ₗ[ℝ] ℝ := LinearMap.toSpanSingleton ℝ ℝ (-1/(1-b))
  let grad := fun i : ℤ × Bool => if i.2 then a else d
  let c := fun i : ℤ × Bool => if i.2 then -(i.1:ℝ)/b else ((i.1:ℝ)+1)/(1-b)
  have gen : Genuine (gmi b) := by
    intro v hv
    by_contra ne
    have e := hv 0 (b/v)
    rw [smul_eq_mul,div_mul_cancel₀ _ ne,zero_add,(gmiLaws p q).one,(gmiLaws p q).zero] at e
    linarith
  have cover (x : ℝ) : ∃ i, x ∈ C i := by
    rcases le_total x (↑⌊x⌋+b) with h|h
    · exact ⟨(⌊x⌋,true),Int.floor_le _,h⟩
    · exact ⟨(⌊x⌋,false),h,(Int.lt_floor_add_one _).le⟩
  have lf : LocallyFinite C := by
    intro x
    refine ⟨Ioo (x-1) (x+1), Ioo_mem_nhds (by linarith) (by linarith),?_⟩
    apply ((finite_Icc ⌊x-2⌋ ⌊x+1⌋).prod (finite_univ (α := Bool))).subset
    rintro ⟨m,i⟩ ⟨y,hy,hl,hr⟩
    have e : x-2 ≤ (m:ℝ) ∧ (m:ℝ) ≤ x+1 := by
      cases i <;> simp [C] at hy <;> constructor <;> linarith
    exact ⟨⟨by simpa using Int.floor_mono e.1,by simpa using Int.floor_mono e.2⟩,mem_univ _⟩
  have full (i) : (interior (C i)).Nonempty := by
    have nz (x y : ℝ) (h : x < y) : (interior (Icc x y)).Nonempty := by
      rw [interior_Icc]; exact nonempty_Ioo.mpr h
    rcases i with ⟨m,_|_⟩ <;> apply nz <;> linarith
  have aff (i) (x : ℝ) (hx : x ∈ C i) : gmi b x = grad i x + c i := by
    obtain ⟨m,i⟩ := i
    rw [show gmi b x = gmi b (x-m) by simp [gmi]]
    cases i <;> simp [C] at hx
    · rw [rightG p q (by linarith) (by linarith)]
      simp [grad,d,c,LinearMap.toSpanSingleton]
      ring
    · rw [leftG p q (by linarith) (by linarith)]
      simp [grad,a,c,LinearMap.toSpanSingleton]
      ring
  have sub : range grad ⊆ {a,d} := by
    rintro _ ⟨⟨m,i⟩,rfl⟩
    cases i <;> simp [grad]
  have fin := (Set.toFinite {a,d}).subset sub
  have few : (range grad).ncard ≤ 1+1 := by
    exact (ncard_le_ncard sub).trans (by
      by_cases e : a = d
      · simp [e]
      rw [ncard_pair e])
  exact (kPlusOne integers b (gmi b) (k := 1) (by simp) (gmiLaws p q).minimal gen C grad c
    cover lf (by rintro ⟨m,_|_⟩ <;> exact isClosed_Icc)
    (by rintro ⟨m,_|_⟩ <;> exact convex_Icc _ _) full aff fin few).2.1

theorem gmiContinuous : Continuous (gmi b) := by
  have h := gmiLaws p q
  apply regular_sub h.sub h.zero
  rw [Metric.continuousAt_iff]
  intro ε ep
  have dp : 0 < 1-b := by linarith
  refine ⟨min (min b (1-b)) (min (ε*b) (ε*(1-b))),by positivity,?_⟩
  intro x hx
  rw [dist_zero_right,Real.norm_eq_abs] at hx
  rw [Real.dist_eq,h.zero,sub_zero,abs_of_nonneg (h.nn x)]
  simp only [lt_min_iff,abs_lt] at hx
  rcases le_total 0 x with e|e
  · rw [leftG p q e (by linarith [hx.1.1.2]),div_lt_iff₀ p]; exact hx.2.1.2
  · rw [← gper b x 1, Int.cast_one, rightG p q (by linarith [hx.1.2.1]) (by linarith),
      div_lt_iff₀ (by linarith : 0 < 1-b)]
    linarith [hx.2.2.1]

theorem gmiOuter {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : AddSubgroup V} {x : V} {g : V → ℝ} {A : ℝ}
    (m : MinimalValid L x g) (c : ContinuousAt g 0) (a : 0 < A) :
    Facet (integers.prod L) (b+A,x) (merge A b (gmi b) g) :=
  outerFacet (gmiLaws p q).minimal (gmiFacet p q) m a p
    (fun _ h k => leftG p q h k) (.inl c)
end Slope
