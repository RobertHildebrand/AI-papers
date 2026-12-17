import Weighted
import Mathlib.Analysis.LocallyConvex.Separation
open MeasureTheory Delta Set Matrix
open scoped Topology
noncomputable section
namespace Radial
variable {n m : ℕ} {A : Fin m → IV n} {b : IV m} {K : Set (V n)}

set_option backward.isDefEq.respectTransparency false in
theorem support (cv : Convex ℝ K) (h0 : K ∈ 𝓝 0) (c : V n) :
    ∃ u : V n, c ⬝ᵥ u = gauge K c ∧ ∀ a ∈ K, a ⬝ᵥ u ≤ 1 := by
  by_cases hc : c = 0
  · exact ⟨0,by simp [hc],by simp⟩
  let f : V n →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton c (gauge K c) hc
  obtain ⟨φ,hφ,hg⟩ := exists_extension_of_le_sublinear f (gauge K)
    (fun a ha => gauge_smul_of_nonneg ha.le) (gauge_add_le cv (absorbent_nhds_zero h0)) (by
      rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [LinearPMap.mkSpanSingleton'_apply,smul_eq_mul,RingHom.id_apply]
      rcases le_total y 0 with h|h
      · exact (mul_nonpos_of_nonpos_of_nonneg h (gauge_nonneg _)).trans (gauge_nonneg _)
      · rw [gauge_smul_of_nonneg h,smul_eq_mul])
  let u : V n := fun i => φ (Pi.single i 1)
  have E (x : V n) : x ⬝ᵥ u = φ x := by
    have e : ∑ i, x i • (Pi.single i 1 : V n) = x := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    have t := congrArg φ e
    simpa [map_sum, dotProduct, u] using t
  refine ⟨u,?_,fun a ha => (E a).le.trans ((hg a).trans (gauge_le_one_of_mem ha))⟩
  rw [E, ← f.domain.coe_mk c (Submodule.mem_span_singleton_self _), hφ,
    LinearPMap.mkSpanSingleton'_apply_self]

theorem inside_body (cv : Convex ℝ K) (h0 : K ∈ 𝓝 0)
    (ha : ∀ i, realRows A i ∈ K) {x : IV n} (hx : feasible A b x) :
    body A b x ⊆ K := by
  apply convexHull_min _ cv
  rintro _ (rfl|⟨i,rfl⟩)
  · exact mem_of_mem_nhds h0
  have h := sn hx i
  exact cv.smul_mem_of_zero_mem (mem_of_mem_nhds h0) (ha i)
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

theorem center_mem {L : Set (V n)} (cv : Convex ℝ L) {c : V n}
    (h : overlap L c ≠ 0) : c ∈ L := by
  by_contra hc
  apply h
  unfold overlap
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  apply indicator_of_notMem
  intro hz
  have E := cv hy hz (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply hc
  convert E using 1
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

def optimum (A : Fin m → IV n) (b : IV m) (c : V n) :=
  sSup ((fun y => c ⬝ᵥ castV y) '' {y | feasible A b y})

def height (A : Fin m → IV n) (b : IV m) (K : Set (V n)) (c : V n) (x : IV n) :=
  1-clip K c+c ⬝ᵥ castV x-optimum A b c

theorem height_bounds (cv : Convex ℝ K) (h0 : K ∈ 𝓝 0)
    (ha : ∀ i, realRows A i ∈ K) {x : IV n} (hx : feasible A b x)
    {c : V n} (hc : c ∈ body A b x) :
    0 ≤ height A b K c x ∧ height A b K c x ≤ 1-clip K c := by
  obtain ⟨u,hu,hs⟩ := support cv h0 c
  have clipEq : clip K c = c ⬝ᵥ u := by
    rw [hu,clip,min_eq_left (gauge_le_one_of_mem (inside_body cv h0 ha hx hc))]
  let S := (fun y => c ⬝ᵥ castV y) '' {y | feasible A b y}
  have mem : c ⬝ᵥ castV x ∈ S := ⟨x,hx,rfl⟩
  have upper : 1-clip K c + c ⬝ᵥ castV x ∈ upperBounds S := by
    rintro _ ⟨y,hy,rfl⟩
    have H := translated hx (castV y) u (fun i => by
      rw [realRows,castdot]; exact_mod_cast (show feasible A b y from hy) i)
      (fun i => hs _ (ha i)) c hc
    rw [dotProduct_add,dotProduct_sub] at H
    rw [clipEq]
    linarith
  have lo : c ⬝ᵥ castV x ≤ sSup S := le_csSup ⟨_,upper⟩ mem
  have hi := csSup_le (show S.Nonempty from ⟨_,mem⟩) upper
  unfold height optimum
  unfold S at lo hi
  constructor <;> linarith
#print axioms support
#print axioms inside_body
#print axioms center_mem
#print axioms height_bounds
end Radial
