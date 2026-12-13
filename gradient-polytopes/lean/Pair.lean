import Realization
open Filter Topology Set
noncomputable section
namespace Slope
def unitForm : ℝ →ₗ[ℝ] ℝ := LinearMap.id
theorem gmiTemplates {b : ℝ} (p : 0 < b) (q : b < 1) :
    Templates (gmi b) {(1/b) • unitForm,(-1/(1-b)) • unitForm} := by
  intro x
  let t := Int.fract x
  have nt : 0 ≤ t := Int.fract_nonneg _
  have lt : t < 1 := Int.fract_lt_one _
  have shift (y : ℝ) : gmi b y = gmi b (t+(y-x)) := by
    rw [show t+(y-x) = y-↑⌊x⌋ by unfold t;linarith [Int.self_sub_fract x]]
    simp [gmi]
  have a (y : ℝ) (ht : t ≤ b) (h0 : 0 ≤ t+(y-x)) (h : t+(y-x) ≤ b) :
      gmi b y = gmi b x + ((1/b) • unitForm) (y-x) := by
    rw [shift y,← fracG b x,leftG p q h0 h,leftG p q nt ht]
    simp only [LinearMap.smul_apply,smul_eq_mul,unitForm,LinearMap.id_apply]
    ring
  have c (y : ℝ) (ht : b ≤ t) (h0 : b ≤ t+(y-x)) (h : t+(y-x) ≤ 1) :
      gmi b y = gmi b x + ((-1/(1-b)) • unitForm) (y-x) := by
    rw [shift y,← fracG b x,rightG p q h0 h,rightG p q ht lt.le]
    simp only [LinearMap.smul_apply,smul_eq_mul,unitForm,LinearMap.id_apply]
    ring
  have left := show ((1/b) • unitForm) ∈ ({(1/b) • unitForm,(-1/(1-b)) • unitForm} :
    Set (ℝ →ₗ[ℝ] ℝ)) from Or.inl rfl
  have right := show ((-1/(1-b)) • unitForm) ∈ ({(1/b) • unitForm,(-1/(1-b)) • unitForm} :
    Set (ℝ →ₗ[ℝ] ℝ)) from Or.inr rfl
  rcases nt.eq_or_lt with z|pos
  · filter_upwards [Ioo_mem_nhds (show x+b-1<x by linarith) (show x<x+b by linarith)] with y hy
    obtain ⟨l,r⟩ := hy
    rcases le_total x y with k|k
    · exact ⟨_,left,a y (by linarith) (by linarith) (by linarith)⟩
    refine ⟨_,right,?_⟩
    rw [shift y,← gper b (t+(y-x)) 1,Int.cast_one,rightG p q (by linarith) (by linarith),
        ← fracG b x,← show (0:ℝ) = Int.fract x from z,(gmiLaws p q).zero,← z]
    simp only [LinearMap.smul_apply,smul_eq_mul,unitForm,LinearMap.id_apply]
    ring
  rcases lt_trichotomy t b with l|l|l
  · filter_upwards [Ioo_mem_nhds (show x-t<x by linarith) (show x<x+b-t by linarith)] with y hy
    obtain ⟨u,v⟩ := hy
    exact ⟨_,left,a y l.le (by linarith) (by linarith)⟩
  · filter_upwards [Ioo_mem_nhds (show x-t<x by linarith) (show x<x+1-t by linarith)] with y hy
    obtain ⟨u,v⟩ := hy
    rcases le_total x y with e|e
    · exact ⟨_,right,c y l.ge (by linarith) (by linarith)⟩
    exact ⟨_,left,a y l.le (by linarith) (by linarith)⟩
  · filter_upwards [Ioo_mem_nhds (show x+b-t<x by linarith) (show x<x+1-t by linarith)] with y hy
    obtain ⟨u,v⟩ := hy
    exact ⟨_,right,c y l.le (by linarith) (by linarith)⟩

theorem oppositePair {n k : ℕ} {g : Forms (Space n) k} {r : ℝ} {b : Space n}
    (pr : 0 < r) (rad : Inradius g r) (sep : ∀ z ∈ lattice n, 1 ≤ r * ‖b-z‖)
    (ex : Exposed g) (i : Fin n) {t : ℝ} (pt : 0 < t)
    (plus : t • (LinearMap.proj i : Space n →ₗ[ℝ] ℝ) ∈ range g)
    (minus : (-t) • (LinearMap.proj i : Space n →ₗ[ℝ] ℝ) ∈ range g) :
    ∃ π, MinimalValid (lattice n) b π ∧ grads π = range g ∧ Pieces π g ∧ Genuine π ∧
      (Indecomposable g → Facet (lattice n) b π ∧ Extreme (lattice n) b π) := by
  apply realization (latticeSparse n) pr rad sep ex (LinearMap.proj i : Space n →ₗ[ℝ] ℝ)
    (fun v hv => hv i) (gmiLaws (b := 1/2) (by norm_num) (by norm_num)).minimal
    (gmiTemplates (by norm_num) (by norm_num)) (t/2) (by positivity)
  rintro p (rfl|rfl)
  · convert plus using 1
    ext x
    simp [unitForm]; ring
  · convert minus using 1
    ext x
    simp [unitForm]; ring
end Slope
#print axioms Slope.oppositePair
