import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

open Finset
noncomputable section
namespace Andrews
variable {V F : Type} [Fintype V] [Nonempty V] {d : ℕ}

lemma amgm (a : V → ℝ) (ha : ∀ v, 0 ≤ a v) :
    ∏ v, a v ≤ ((∑ v, a v) / (Fintype.card V : ℝ)) ^ Fintype.card V := by
  have hm := Fintype.card_pos (α := V)
  have h := Real.geom_mean_le_arith_mean univ (fun _ : V => (1 : ℝ)) a
    (by simp) (by simp; positivity) (fun i _ => ha i)
  simp only [Real.rpow_one, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] at h
  have hp := prod_nonneg (s := univ) (fun i _ => ha i)
  have t := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h (Fintype.card V)
  rwa [Real.rpow_inv_natCast_pow hp hm.ne'] at t

theorem aggregate (a b : V → ℝ) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (h : ∀ v, 1 ≤ a v ^ d * b v) :
    (Fintype.card V : ℝ) ^ (d+1) ≤ (∑ v, a v) ^ d * ∑ v, b v := by
  have hm : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have p : 1 ≤ (∏ v, a v)^d * ∏ v, b v := by
    rw [← prod_pow, ← prod_mul_distrib]
    exact one_le_prod (fun i _ => h i)
  have t := p.trans (mul_le_mul (pow_le_pow_left₀ (prod_nonneg (fun i _ => ha i)) (amgm a ha) d)
    (amgm b hb) (prod_nonneg (fun i _ => hb i)) (pow_nonneg (pow_nonneg (div_nonneg (sum_nonneg fun i _ => ha i) hm.le) _) _))
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow, div_pow, div_mul_div_comm, ← pow_succ, div_pow] at t
  rw [le_div_iff₀ (by positivity), one_mul] at t
  exact le_of_pow_le_pow_left₀ Fintype.card_pos.ne'
    (mul_nonneg (pow_nonneg (sum_nonneg (fun i _ => ha i)) d) (sum_nonneg (fun i _ => hb i))) t

variable [Fintype F] [DecidableEq F]
structure Data (V F : Type) [Fintype V] [Fintype F] [DecidableEq F] (d : ℕ) where
  dim : 0 < d
  height : F → ℝ
  pos : ∀ f, 0 < height f
  area : F → ℝ
  choose : V → Fin d → F
  distinct : ∀ v, Function.Injective (choose v)
  normal : F → Fin d → ℤ
  basis : ∀ v, Matrix.det (Matrix.of (fun i => normal (choose v i))) ≠ 0
  capacity : ∀ f, (∑ v, if f ∈ univ.image (choose v) then (1 : ℝ) else 0) ≤ d * area f

namespace Data
variable (P : Data V F d)

def a (v : V) := (∑ i, P.height (P.choose v i)) / (d : ℝ)
def b (v : V) : ℝ :=
  (↑|Matrix.det (Matrix.of (fun i => P.normal (P.choose v i)))| : ℝ) /
    ∏ i, P.height (P.choose v i)

omit [Nonempty V] in
lemma a_nonneg (v : V) : 0 ≤ P.a v :=
  div_nonneg (sum_nonneg fun i _ => (P.pos _).le) (by positivity)

omit [Nonempty V] in
lemma b_nonneg (v : V) : 0 ≤ P.b v :=
  div_nonneg (by positivity) (prod_nonneg fun i _ => (P.pos _).le)

omit [Nonempty V] in
lemma paired (v : V) : 1 ≤ P.a v ^ d * P.b v := by
  have : NeZero d := ⟨P.dim.ne'⟩
  have h : (∏ i, P.height (P.choose v i)) ≤ P.a v ^ d := by
    simpa [a] using amgm (fun i => P.height (P.choose v i)) (fun _ => (P.pos _).le)
  have t : (1 : ℝ) ≤ (↑|Matrix.det (Matrix.of (fun i => P.normal (P.choose v i)))| : ℝ) := by
    exact_mod_cast Int.one_le_abs (P.basis v)
  unfold b
  rw [← mul_div_assoc, le_div_iff₀ (prod_pos (fun i _ => P.pos _)), one_mul]
  exact h.trans (le_mul_of_one_le_right (pow_nonneg (P.a_nonneg v) _) t)


omit [Nonempty V] in
lemma primal : ∑ v, P.a v ≤ ∑ f, P.height f * P.area f := by
  have hd : (0 : ℝ) < d := by exact_mod_cast P.dim
  unfold a
  rw [← sum_div, div_le_iff₀ hd, sum_mul]
  have e (v : V) : (∑ i, P.height (P.choose v i)) =
      ∑ f, P.height f * (if f ∈ univ.image (P.choose v) then (1 : ℝ) else 0) := by
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter,
      univ_inter]
    rw [sum_image (P.distinct v).injOn]
  simp_rw [e]
  rw [sum_comm]
  refine sum_le_sum fun f _ => ?_
  rw [← mul_sum, mul_assoc, mul_comm (P.area f)]
  exact mul_le_mul_of_nonneg_left (P.capacity f) (P.pos f).le

theorem polar {U B : ℝ} (decomp : ∑ f, P.height f * P.area f = U)
    (pack : ∑ v, P.b v ≤ B) :
    (Fintype.card V : ℝ) ^ (d+1) ≤ U ^ d * B := by
  have h := P.primal.trans_eq decomp
  have ha := sum_nonneg (s := univ) (fun i _ => P.a_nonneg i)
  exact (aggregate P.a P.b P.a_nonneg P.b_nonneg P.paired).trans
    (mul_le_mul (pow_le_pow_left₀ ha h _) pack (sum_nonneg fun i _ => P.b_nonneg i)
      (pow_nonneg (ha.trans h) _))

theorem andrews {U B C : ℝ} (decomp : ∑ f, P.height f * P.area f = U)
    (pack : ∑ v, P.b v ≤ B) (santalo : U * B ≤ C ^ 2) :
    (Fintype.card V : ℝ) ^ (d+1) ≤ C ^ 2 * U ^ (d-1) := by
  have hu := (sum_nonneg (s := univ) (fun i _ => P.a_nonneg i)).trans (P.primal.trans_eq decomp)
  apply (P.polar decomp pack).trans
  calc
    _ = U * B * U ^ (d-1) := by
      have e := pow_succ U (d-1)
      rw [Nat.sub_add_cancel P.dim] at e
      rw [e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right santalo (pow_nonneg hu _)

open MeasureTheory

/-- The open cone truncated by the simplex base. The origin is excluded. -/
def cell (y : F → Fin d → ℝ) (v : V) : Set (Fin d → ℝ) :=
  {x | ∃ c : Fin d → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i < 1 ∧
    x = fun j => ∑ i, c i * y (P.choose v i) j}

/-- Score against the translated vertex. -/
def score (p : V → Fin d → ℝ) (v : V) (x : Fin d → ℝ) : ℝ :=
  ∑ j, p v j * x j

def body (p : V → Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ w, score p w x ≤ 1}

omit [Nonempty V] in
lemma winner (p : V → Fin d → ℝ) (y : F → Fin d → ℝ)
    (active : ∀ v i, score p v (y (P.choose v i)) = 1)
    (valid : ∀ w f, score p w (y f) ≤ 1)
    (strict : ∀ v w, v ≠ w → ∃ i, score p w (y (P.choose v i)) < 1)
    (v : V) {x} (hx : x ∈ P.cell y v) :
    x ∈ body p ∧ ∀ w, v ≠ w → score p w x < score p v x := by
  obtain ⟨c, hc, hs, rfl⟩ := hx
  have eq (w : V) :
      score p w (fun j => ∑ i, c i * y (P.choose v i) j) =
      ∑ i, c i * score p w (y (P.choose v i)) := by
    unfold score
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  have term (w : V) (i : Fin d) : c i * score p w (y (P.choose v i)) ≤ c i :=
    mul_le_of_le_one_right (hc i).le (valid w _)
  constructor
  · intro w
    rw [eq]
    exact (sum_le_sum (fun i _ => term w i)).trans hs.le
  · intro w hw
    rw [eq, eq]
    simp_rw [active, mul_one]
    obtain ⟨i,hi⟩ := strict v w hw
    exact sum_lt_sum (fun j _ => term w j)
      ⟨i, mem_univ _, by simpa using mul_lt_mul_of_pos_left hi (hc i)⟩

/-- Given the two volume formulae and incidence conditions, derive packing
and the powered form of the vertex bound. The measure is normalized. -/
theorem fromCells [MeasurableSpace (Fin d → ℝ)]
    (μ : Measure (Fin d → ℝ)) (p : V → Fin d → ℝ) (y : F → Fin d → ℝ)
    (active : ∀ v i, score p v (y (P.choose v i)) = 1)
    (valid : ∀ w f, score p w (y f) ≤ 1)
    (strict : ∀ v w, v ≠ w → ∃ i, score p w (y (P.choose v i)) < 1)
    (finite : μ (body p) ≠ ⊤)
    (meas : ∀ v, MeasurableSet (P.cell y v))
    (simplex : ∀ v, μ.real (P.cell y v) = P.b v)
    {U C : ℝ} (decomp : ∑ f, P.height f * P.area f = U)
    (santalo : U * μ.real (body p) ≤ C ^ 2) :
    (Fintype.card V : ℝ) ^ (d+1) ≤ C ^ 2 * U ^ (d-1) := by
  have win := P.winner p y active valid strict
  have sub (v : V) : P.cell y v ⊆ body p := fun _ h => (win v h).1
  have dis : Set.PairwiseDisjoint (↑(univ : Finset V)) (P.cell y) := by
    intro v _ w _ hvw
    exact Set.disjoint_left.mpr fun x hx hy =>
      lt_asymm ((win v hx).2 w hvw) ((win w hy).2 v (Ne.symm hvw))
  apply P.andrews decomp _ santalo
  simp_rw [← simplex]
  rw [← measureReal_biUnion_finset dis (fun v _ => meas v)
    (fun v _ => ne_top_of_le_ne_top finite (measure_mono (sub v)))]
  exact measureReal_mono (Set.iUnion₂_subset fun v _ => sub v) finite

end Data
end Andrews
#print axioms Andrews.Data.polar
#print axioms Andrews.Data.fromCells

namespace Andrews
/-- Extract the explicit coefficient and volume exponent from the powered inequality. -/
theorem extract {d : ℕ} {m U C : ℝ} (hu : 0 ≤ U) (hc : 0 ≤ C)
    (bound : m^(d+1) ≤ C^2 * U^(d-1)) :
    m ≤ C^((2:ℝ)/(↑(d+1 : ℕ):ℝ)) * U^((↑(d-1 : ℕ):ℝ)/(↑(d+1 : ℕ):ℝ)) := by
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (by positivity)
  rw [mul_pow, div_eq_mul_inv, div_eq_mul_inv]
  have e : (2:ℝ) = ↑(2:ℕ) := by norm_num
  rw [e, Real.rpow_natCast_mul hc, Real.rpow_natCast_mul hu,
    Real.rpow_inv_natCast_pow (pow_nonneg hc _) (Nat.succ_ne_zero d),
    Real.rpow_inv_natCast_pow (pow_nonneg hu _) (Nat.succ_ne_zero d)]
  exact bound
end Andrews
#print axioms Andrews.extract

namespace Andrews
open Finset
/-- Derive the capacity field from a finite facet triangulation.
Each simplex is encoded by the set of its vertices. -/
theorem capacity_of_cover {V F : Type} [Fintype V] [DecidableEq V] [DecidableEq F]
    {d : ℕ} (choose : V → Fin d → F) (f : F) (T : Finset (Finset V))
    (area : ℝ) (size : ∀ s ∈ T, s.card ≤ d)
    (cover : ∀ v, f ∈ univ.image (choose v) → ∃ s ∈ T, v ∈ s)
    (units : (T.card : ℝ) ≤ area) :
    (∑ v, if f ∈ univ.image (choose v) then (1:ℝ) else 0) ≤ d * area := by
  let S := univ.filter (fun v => f ∈ univ.image (choose v))
  have sub : S ⊆ T.biUnion id := by
    intro v hv
    obtain ⟨s,hs,hvs⟩ := cover v (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨s,hs,hvs⟩
  have count : S.card ≤ d * T.card := calc
    _ ≤ (T.biUnion id).card := card_le_card sub
    _ ≤ ∑ s ∈ T, s.card := card_biUnion_le
    _ ≤ ∑ _s ∈ T, d := sum_le_sum size
    _ = _ := by simp [Nat.mul_comm]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact (show (S.card : ℝ) ≤ d * (T.card : ℝ) by exact_mod_cast count).trans
    (mul_le_mul_of_nonneg_left units (by positivity))
end Andrews
#print axioms Andrews.capacity_of_cover
