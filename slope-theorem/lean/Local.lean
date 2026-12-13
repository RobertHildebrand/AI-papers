import Base
import Mathlib.Topology.Instances.RealVectorSpace
open Filter Topology Set
noncomputable section
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def divN (n : ℕ) (x : V) := (n : ℝ)⁻¹ • x
theorem small (x : V) : Tendsto (fun n => divN n x) atTop (𝓝 0) := by
  simpa [divN] using ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul
    (tendsto_const_nhds (x := x)))
theorem extend (f : V → ℝ) (bd : ∀ x, f x ∈ Icc (-1) 1)
    (add : ∀ᶠ p : V × V in 𝓝 0, f (p.1+p.2) = f p.1 + f p.2) :
    ∃ q : V →ₗ[ℝ] ℝ, ∀ᶠ x in 𝓝 0, f x = q x := by
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff.mp add
  have A (x y : V) (hx : ‖x‖ < r) (hy : ‖y‖ < r) : f (x+y) = f x + f y :=
    ha (y := (x,y)) (by simpa [dist_zero_right, Prod.norm_def] using And.intro hx hy)
  have z : f 0 = 0 := by
    have := A 0 0 (by simpa) (by simpa)
    simp at this
    exact this
  have mul (x : V) (hx : ‖x‖ < r) (n : ℕ) (hn : 0 < n) :
      f x = n * f (divN n x) := by
    have en : (n : ℝ) ≠ 0 := by positivity
    have E (m : ℕ) (hm : m ≤ n) : ‖(m : ℝ) • divN n x‖ < r := by
      rw [divN, smul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (by rw [← div_eq_mul_inv, div_le_one (by positivity : (0:ℝ) < n)]; exact_mod_cast hm)) hx
    have B (m : ℕ) (hm : m ≤ n) : f ((m : ℝ) • divN n x) = m * f (divN n x) := by
      induction m with
      | zero => simp [z]
      | succ m ih =>
        rw [Nat.cast_succ, add_smul, one_smul, A _ _ (E m (by omega))
          (by simpa using E 1 hn), ih (by omega), add_mul, one_mul]
    simpa [divN, smul_smul, en] using B n le_rfl
  have uniq (x : V) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
      (h : ‖divN n x‖ < r) (k : ‖divN m x‖ < r) :
      n * f (divN n x) = m * f (divN m x) := by
    rw [mul _ h m hm, mul _ k n hn]
    simp only [divN, smul_smul]
    rw [mul_comm (m : ℝ)⁻¹]; ring
  choose N H using fun x : V => ((eventually_gt_atTop (0:ℕ)).and
    ((small x).norm.eventually (gt_mem_nhds (by simpa : ‖(0:V)‖ < r)) 
      )).exists
  let g (x : V) := N x * f (divN (N x) x)
  have eq (x : V) : ∀ᶠ n : ℕ in atTop, g x = n * f (divN n x) := by
    filter_upwards [eventually_gt_atTop 0, (small x).norm.eventually
      (gt_mem_nhds (by simpa : ‖(0:V)‖ < r))] with n hn h using
      uniq x _ n (H x).1 hn (H x).2 h
  have near : ∀ᶠ x in 𝓝 (0:V), f x = g x := by
    filter_upwards [(continuousAt_id (x := (0:V))).norm (gt_mem_nhds (by simpa : ‖(0:V)‖ < r))]
      with x hx using mul x hx _ (H x).1
  have ga (x y : V) : g (x+y) = g x + g y := by
    obtain ⟨n,h1,h2,h3,h4⟩ := ((eq (x+y)).and ((eq x).and ((eq y).and
      (((small x).prodMk_nhds (small y)).eventually add)))).exists
    change f (divN n x + divN n y) = _ at h4
    rw [h1,h2,h3,show divN n (x+y) = divN n x + divN n y by simp [divN,smul_add],h4,mul_add]
  let G : V →+ ℝ := ⟨⟨g, by simpa using ga 0 0⟩,ga⟩
  have cg : Continuous G := G.continuous_of_isBounded_nhds_zero near
    ((Metric.isBounded_Icc (-1:ℝ) 1).subset (by rintro _ ⟨x,hx,rfl⟩; change g x ∈ _; rw [← show f x = g x from hx]; exact bd x))
  exact ⟨(G.toRealLinearMap cg).toLinearMap,near⟩
end Slope
