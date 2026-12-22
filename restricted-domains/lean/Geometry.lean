import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Extreme
import Lift
import Residue
noncomputable section
namespace Grid
open Finset
variable {J X : Type} [Fintype J]

def emb (v : J → ℕ) : J → ℝ := fun i => v i
def form (a : J → ℝ) : (J → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl
    intro i _
    ring

theorem represent (f : (J → ℝ) →ₗ[ℝ] ℝ) : ∃ a, ∀ x, f x = form a x := by
  classical
  refine ⟨fun i => f (fun j => if i = j then 1 else 0),fun x => ?_⟩
  calc
    f x = f (∑ i, x i • fun j => if i = j then (1:ℝ) else 0) := congrArg f (pi_eq_sum_univ x)
    _ = _ := by simp [map_sum,form,mul_comm]

omit [Fintype J] in
/-- Over a hull the whole maximizing face is the hull of the maximizing generators. -/
theorem opt_hull (A : Set (J → ℝ)) (f : (J → ℝ) →ₗ[ℝ] ℝ) (b : ℝ)
    (h : ∀ x ∈ A, f x ≤ b) :
    (∀ x ∈ convexHull ℝ A, f x ≤ b) ∧
    {x ∈ convexHull ℝ A | f x = b} = convexHull ℝ {x ∈ A | f x = b} := by
  have hc : Convex ℝ {x ∈ convexHull ℝ A | f x = b} := by
    intro x hx y hy c d h1 h2 hab
    refine ⟨convex_convexHull ℝ A hx.1 hy.1 h1 h2 hab,?_⟩
    simp only [map_add,map_smul,hx.2,hy.2,smul_eq_mul]
    rw [← add_mul,hab,one_mul]
  refine ⟨fun _ hx => convexHull_min (t := {x | f x ≤ b}) (fun x hx => h x hx)
    (convex_halfSpace_le f.isLinear b) hx,Set.Subset.antisymm ?_
    (convexHull_min (fun x hx => ⟨subset_convexHull ℝ A hx.1,hx.2⟩) hc)⟩
  rintro x ⟨hx,he⟩
  obtain ⟨ι,fi,z,w,hz,_,hw,hm,hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hz' (i : ι) := hz (Set.mem_range_self i)
  have hu (i : ι) : f (z i) = b := by
    refine (h _ (hz' i)).antisymm ?_
    by_contra! hn
    have hl := sum_lt_sum (s:=univ)
      (fun j _ => mul_le_mul_of_nonneg_left (h _ (hz' j)) (hw j).le)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left hn (hw i)⟩
    rw [← sum_mul,hm,one_mul] at hl
    have heq := congrArg f hx'
    simp only [map_sum,map_smul,smul_eq_mul,he] at heq
    exact (ne_of_lt hl) heq
  rw [← hx']
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => (hw i).le) hm
    (fun i _ => subset_convexHull ℝ _ ⟨hz' i,hu i⟩)

theorem outside {A : Set (J → ℝ)} (hf : A.Finite) {x : J → ℝ}
    (hx : x ∉ convexHull ℝ A) : ∃ a, ∀ y ∈ A, form a y < form a x := by
  obtain ⟨f,r,hl,hr⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ A)
    hf.isCompact_convexHull.isClosed hx
  obtain ⟨a,ha⟩ := represent f.toLinearMap
  refine ⟨a,fun y hy => ?_⟩
  rw [← ha,← ha]
  exact (hl y (subset_convexHull ℝ _ hy)).trans hr

theorem vertex_iff {A : Set (J → ℝ)} (hf : A.Finite) {x : J → ℝ} (hx : x ∈ A) :
    x ∈ (convexHull ℝ A).extremePoints ℝ ↔
    ∃ a, ∀ y ∈ A, x ≠ y → form a y < form a x := by
  constructor
  · intro he
    have hc := ((convex_convexHull ℝ A).mem_extremePoints_iff_convex_diff.mp he).2
    have hn : x ∉ convexHull ℝ (A \ {x}) := fun h =>
      (convexHull_min (Set.diff_subset_diff_left (subset_convexHull ℝ A)) hc h).2 rfl
    obtain ⟨a,ha⟩ := outside hf.diff hn
    exact ⟨a,fun y hy ne => ha y ⟨hy,Ne.symm ne⟩⟩
  · rintro ⟨a,ha⟩
    have hi (y) (hy : y ∈ A) : form a y ≤ form a x := by
      by_cases eq : x = y
      · rw [eq]
      exact (ha y hy eq).le
    obtain ⟨hu,he⟩ := opt_hull A _ _ hi
    have eq : {y ∈ A | form a y = form a x} = {x} := by
      ext y
      exact ⟨fun h => by by_contra hn; exact (ha y h.1 (Ne.symm hn)).ne h.2,
        fun h => by change y = x at h; subst y; exact ⟨hx,rfl⟩⟩
    rw [eq,convexHull_singleton] at he
    rw [mem_extremePoints]
    refine ⟨subset_convexHull ℝ A hx,?_⟩
    rintro y hy z hz ⟨c,d,hc,hd,hcd,comb⟩
    have h0 := congrArg (form a) comb
    simp only [map_add,map_smul,smul_eq_mul] at h0
    have h1 := mul_nonneg hc.le (sub_nonneg.mpr (hu y hy))
    have h2 := mul_nonneg hd.le (sub_nonneg.mpr (hu z hz))
    have equal : c * (form a x - form a y) + d * (form a x - form a z) = 0 := by
      linarith [congrArg (· * form a x) hcd]
    have h3 := (mul_eq_zero.mp (by linarith : c * (form a x - form a y) = 0)).resolve_left hc.ne'
    have h4 := (mul_eq_zero.mp (by linarith : d * (form a x - form a z) = 0)).resolve_left hd.ne'
    exact ⟨show y ∈ ({x} : Set _) from he ▸ (show y ∈ {u ∈ convexHull ℝ A | form a u = form a x} from
        ⟨hy,(sub_eq_zero.mp h3).symm⟩),
      show z ∈ ({x} : Set _) from he ▸ (show z ∈ {u ∈ convexHull ℝ A | form a u = form a x} from
        ⟨hz,(sub_eq_zero.mp h4).symm⟩)⟩
end Grid
