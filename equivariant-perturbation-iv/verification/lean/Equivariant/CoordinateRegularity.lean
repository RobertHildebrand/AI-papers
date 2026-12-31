import Equivariant.LocalAdditiveBound
import Equivariant.SubadditiveRegularity
import Equivariant.TriangulationGeometry

namespace Equivariant

def axisVector : Fin 4 → Point := ![(1,0),(-1,0),(0,1),(0,-1)]
def axisOrientation : Fin 4 → Bool := ![true,false,true,false]

lemma axis_triangle_mem (q : ℕ) (hq : 0 < q) (d : Fin 4) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) (1/(q:ℝ))) :
    t • axisVector d ∈ triangle q 0 0 (axisOrientation d) := by
  have hqp : (0:ℝ)<q := by exact_mod_cast hq
  have hqt : (q:ℝ)*t ≤ 1 := by nlinarith [(le_div_iff₀ hqp).mp ht.2]
  fin_cases d
  · norm_num [axisVector,axisOrientation]
    rw [triangle_positive_iff q hq]
    norm_num
    exact ⟨mul_nonneg hqp.le ht.1,hqt⟩
  · norm_num [axisVector,axisOrientation]
    rw [triangle_negative_iff q hq]
    norm_num
    constructor <;> nlinarith [mul_nonneg hqp.le ht.1]
  · norm_num [axisVector,axisOrientation]
    rw [triangle_positive_iff q hq]
    norm_num
    exact ⟨mul_nonneg hqp.le ht.1,hqt⟩
  · norm_num [axisVector,axisOrientation]
    rw [triangle_negative_iff q hq]
    norm_num
    constructor <;> nlinarith [mul_nonneg hqp.le ht.1]

/-- The four local ray-additivity conditions used for competitor
regularity follow directly from piecewise affinity on the two triangles
at the origin. -/
theorem piecewise_affine_axis_additive (q : ℕ) (hq : 0 < q)
    (π : Point → ℝ) (hπ : PiecewiseAffine q π) (h0 : π 0=0) :
    ∀ d : Fin 4, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s+t ≤ 1/(q:ℝ) →
      π ((s+t) • axisVector d)=π (s • axisVector d)+π (t • axisVector d) := by
  intro d
  obtain ⟨a,b,c,hc⟩ := hπ.2 0 0 (axisOrientation d)
  have hqpos : (0:ℝ)<1/(q:ℝ) := by positivity
  have hcz := hc 0 (by simpa using axis_triangle_mem q hq d 0 ⟨le_rfl,hqpos.le⟩)
  have hc0 : c=0 := by simpa [h0] using hcz.symm
  have hval : ∀ r ∈ Set.Icc (0:ℝ) (1/(q:ℝ)),
      π (r • axisVector d)=r*(a*(axisVector d).1+b*(axisVector d).2) := by
    intro r hr
    rw [hc _ (axis_triangle_mem q hq d r hr),hc0]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  intro s t hs ht hst
  rw [hval (s+t) ⟨by linarith,hst⟩,hval s ⟨hs,by linarith⟩,hval t ⟨ht,by linarith⟩]
  ring

/-- Four nonnegative, locally additive ray profiles imply a local norm
bound, hence global Lipschitz regularity. Exact linearity of those profiles
is unnecessary. -/
theorem coordinate_additivity_lipschitz (u : Point → ℝ) (h0 : u 0=0)
    (hnonneg : ∀ x, 0 ≤ u x) (hsub : SubadditiveProfile u)
    (δ : ℝ) (hδ : 0 < δ)
    (hadd : ∀ d : Fin 4, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s+t ≤ δ →
      u ((s+t) • axisVector d)=u (s • axisVector d)+u (t • axisVector d)) :
    ∃ K : NNReal, LipschitzWith K u := by
  let C : ℝ := ∑ d : Fin 4, 2*u (δ • axisVector d)/δ
  have hterms : ∀ d : Fin 4, 0 ≤ 2*u (δ • axisVector d)/δ :=
    fun d => div_nonneg (mul_nonneg (by norm_num) (hnonneg _)) hδ.le
  have hC : 0 ≤ C := Finset.sum_nonneg (fun d _ => hterms d)
  have hray : ∀ d : Fin 4, ∀ t ∈ Set.Icc (0:ℝ) δ,
      u (t • axisVector d) ≤ C*t := by
    intro d t ht
    have h := nonnegative_local_additive_bound (fun r => u (r • axisVector d)) δ hδ
      (fun r _ => hnonneg _) (hadd d) t ht
    have hle : 2*u (δ • axisVector d)/δ ≤ C :=
      Finset.single_le_sum (fun d _ => hterms d) (Finset.mem_univ d)
    exact h.trans (mul_le_mul_of_nonneg_right hle ht.1)
  have hxaxis : ∀ t : ℝ, |t| ≤ δ → u (t,0) ≤ C*|t| := by
    intro t ht
    by_cases hp : 0 ≤ t
    · have h := hray 0 t ⟨hp,by simpa [abs_of_nonneg hp] using ht⟩
      simpa [axisVector,abs_of_nonneg hp] using h
    · have hn : t ≤ 0 := le_of_not_ge hp
      have h := hray 1 (-t) ⟨by linarith,by simpa [abs_of_nonpos hn] using ht⟩
      simpa [axisVector,abs_of_nonpos hn] using h
  have hyaxis : ∀ t : ℝ, |t| ≤ δ → u (0,t) ≤ C*|t| := by
    intro t ht
    by_cases hp : 0 ≤ t
    · have h := hray 2 t ⟨hp,by simpa [abs_of_nonneg hp] using ht⟩
      simpa [axisVector,abs_of_nonneg hp] using h
    · have hn : t ≤ 0 := le_of_not_ge hp
      have h := hray 3 (-t) ⟨by linarith,by simpa [abs_of_nonpos hn] using ht⟩
      simpa [axisVector,abs_of_nonpos hn] using h
  let K : NNReal := ⟨2*C,by positivity⟩
  refine ⟨K,local_subadditive_lipschitz u h0 hsub δ hδ K ?_⟩
  intro x hx
  have hx1 : |x.1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le x
  have hx2 : |x.2| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le x
  have hs := hsub (x.1,0) (0,x.2)
  have he : ((x.1,0) : Point)+(0,x.2)=x := by ext <;> simp
  rw [he] at hs
  have h1 := hxaxis x.1 (hx1.trans hx)
  have h2 := hyaxis x.2 (hx2.trans hx)
  change u x ≤ (2*C)*‖x‖
  nlinarith

/-- Complete competitor regularity from coarse piecewise affinity and
inclusion of the original additivity domain. No continuity of the competitor
and no interval-lemma hypothesis are assumed. -/
theorem additive_competitor_lipschitz (q : ℕ) (hq : 0 < q)
    (π u : Point → ℝ) (hπ : PiecewiseAffine q π) (hπ0 : π 0=0)
    (hu0 : u 0=0) (hnonneg : ∀ x, 0 ≤ u x) (hsub : SubadditiveProfile u)
    (hE : ∀ x y, π x+π y=π (x+y) → u x+u y=u (x+y)) :
    ∃ K : NNReal, LipschitzWith K u := by
  apply coordinate_additivity_lipschitz u hu0 hnonneg hsub (1/(q:ℝ)) (by positivity)
  intro d s t hs ht hst
  have h := piecewise_affine_axis_additive q hq π hπ hπ0 d s t hs ht hst
  have he : (s+t) • axisVector d=s • axisVector d+t • axisVector d := add_smul _ _ _
  rw [he] at h ⊢
  exact (hE _ _ h.symm).symm

end Equivariant
