import Minkowski.ArrayTU
import Mathlib.Data.Real.Basic
open Matrix
namespace Minkowski.Integral

def Whole (x : ℝ) := ∃ n : ℤ, x = n

theorem combination {ι : Type*} (s : Finset ι) (a : ι → ℤ) (x : ι → ℝ)
    (hx : ∀ i ∈ s, Whole (x i)) : Whole (∑ i ∈ s, (a i:ℝ)*x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n,hn⟩ := hx i (by simp)
    obtain ⟨m,hm⟩ := ih (fun j hj => hx _ (Finset.mem_insert_of_mem hj))
    exact ⟨a i*n+m,by rw [Finset.sum_insert hi,hm,hn];push_cast;rfl⟩

variable {n : ℕ}
theorem square (B : Matrix (Fin n) (Fin n) ℤ) (ne : B.det ≠ 0) :
    B.det ∈ Set.range SignType.cast ↔
      ∀ x : Fin n → ℝ, (∀ i, Whole (∑ j, (B i j:ℝ)*x j)) → ∀ i, Whole (x i) := by
  constructor
  · rintro ⟨s,e⟩ x h i
    have hz := combination Finset.univ (B.adjugate i) (fun r => ∑ j, (B r j:ℝ)*x j)
      (fun r _ => h r)
    have eq : (∑ r, (B.adjugate i r:ℝ) * ∑ j, (B r j:ℝ)*x j) = (B.det:ℝ)*x i := by
      simp only [Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,← Int.cast_mul,← Int.cast_sum,← Matrix.mul_apply,
        Matrix.adjugate_mul,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
      simp
    rw [eq] at hz
    obtain ⟨m,hm⟩ := hz
    cases s <;> simp at e <;> rw [← e] at hm ne <;> simp at hm ne
    all_goals first | exact ⟨m,hm⟩ | exact ⟨-m,by push_cast;linarith⟩
  · intro solve
    have d : (B.det:ℝ) ≠ 0 := by exact_mod_cast ne
    let col (j i : Fin n) := (B.adjugate i j:ℝ)/(B.det:ℝ)
    have eq (i j) : (∑ t, (B i t:ℝ)*col j t) = ((1 : Matrix (Fin n) (Fin n) ℤ) i j:ℝ) := by
      simp only [col,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul,← Int.cast_mul,← Int.cast_sum,
        ← Matrix.mul_apply,Matrix.mul_adjugate,Matrix.smul_apply,smul_eq_mul]
      rw [Int.cast_mul,mul_comm (B.det:ℝ),mul_assoc,mul_inv_cancel₀ d,mul_one]
    have total (j i) : ∃ z : ℤ, col j i = z :=
      solve (col j) (fun k => ⟨_,eq k j⟩) i
    choose z hz using total
    let Z : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => z j i
    have inv : B * Z = 1 := by
      ext i j
      apply Int.cast_injective (α:=ℝ)
      rw [Matrix.mul_apply,Int.cast_sum]
      simpa only [Z,Matrix.of_apply,Int.cast_mul,hz] using eq i j
    have mul : B.det * Z.det = 1 := by rw [← Matrix.det_mul,inv,Matrix.det_one]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one mul with h|h
    · exact ⟨1,by simp [h]⟩
    · exact ⟨-1,by simp [h]⟩

variable {ρ κ : Type*} [Fintype κ]
/-- Active basis of the integer-level arrangement of A augmented by unit rows.
Free columns are indexed by g. All other coordinates lie on integer levels. -/
def ActiveVertex (A : Matrix ρ κ ℤ) (x : κ → ℝ) :=
  ∃ (r : ℕ) (f : Fin r → ρ) (g : Fin r → κ), Function.Injective f ∧
    Function.Injective g ∧ (A.submatrix f g).det ≠ 0 ∧
    (∀ i, Whole (∑ j, (A (f i) j:ℝ)*x j)) ∧
    ∀ j ∉ Set.range g, Whole (x j)

theorem integral_iff_tu (A : Matrix ρ κ ℤ) :
    (∀ x, ActiveVertex A x → ∀ j, Whole (x j)) ↔ A.IsTotallyUnimodular := by
  classical
  constructor
  · intro all r f g hf hg
    by_cases zero : (A.submatrix f g).det = 0
    · exact ⟨0,by simp [zero]⟩
    apply (square _ zero).mpr
    intro x hx i
    let y := Function.extend g x (fun _ => 0)
    have py (l) : y (g l) = x l := hg.extend_apply _ _ _
    have other (j) (hj : j ∉ Set.range g) : y j = 0 := Function.extend_apply' _ _ _ hj
    suffices active : ActiveVertex A y by rw [← py i]; exact all _ active _
    refine ⟨r,f,g,hf,hg,zero,?_,fun j hj => ⟨0,by rw [other j hj,Int.cast_zero]⟩⟩
    intro l
    have e : (∑ j, (A (f l) j:ℝ)*y j) =
        ∑ j, ((A.submatrix f g) l j:ℝ)*x j := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image g) (Finset.subset_univ _)
        (f := fun j => (A (f l) j:ℝ)*y j) (by
          intro j _ hj
          have ne : j ∉ Set.range g := by simpa using hj
          rw [other _ ne,mul_zero]),Finset.sum_image hg.injOn]
      simp [py]
    rw [e]; exact hx l
  · rintro tu x ⟨r,f,g,hf,hg,ne,h,other⟩ j
    by_cases p : j ∈ Set.range g
    · obtain ⟨i,rfl⟩ := p
      apply (square _ ne).mp (tu r f g hf hg) (x ∘ g) _ i
      intro l
      let s := Finset.univ.image g
      obtain ⟨a,ha⟩ := h l
      obtain ⟨b,hb⟩ := combination (Finset.univ \ s) (A (f l)) x (by
        intro u hu
        exact other _ (by simpa [s] using hu))
      have e := Finset.sum_sdiff (f:=fun u => (A (f l) u:ℝ)*x u) (Finset.subset_univ s)
      rw [ha,hb] at e
      unfold s at e
      rw [Finset.sum_image hg.injOn] at e
      refine ⟨a-b,?_⟩
      simp only [Function.comp_apply,Matrix.submatrix_apply,Int.cast_sub]
      linarith
    · exact other j p
end Minkowski.Integral
