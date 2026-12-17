import Prune
import Base
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
open Set Delta Module
noncomputable section
namespace Residue
variable {n : ℕ} {K : Set (V n)} {x : IV n} {q : ℕ}

/-- The feasible points of the coset, in real coordinates. -/
def part (K : Set (V n)) (x : IV n) (q : ℕ) :=
  {y ∈ K | ∃ u : IV n, y = castV x + (q:ℝ) • castV u}

def irreducible (K : Set (V n)) (x : IV n) :=
  castV x ∈ K ∧ ∀ u : IV n, castV x + castV u ∈ K → castV x - castV u ∈ K → u = 0

lemma step (cv : Convex ℝ K) (hx : irreducible K x) (hq : 0 < q)
    (hd : finrank ℝ (vectorSpan ℝ (part K x q)) ≤ q) :
    castV x ∉ convexHull ℝ (part K x q \ {castV x}) := by
  classical
  intro h
  obtain ⟨ι,fi,z,w,sub,ind,pos,sum,eq⟩ := eq_pos_convex_span_of_mem_convexHull h
  have ne : Nonempty ι := by
    by_contra! h'
    simp at sum
  have card : Fintype.card ι ≤ q+1 := by
    rw [← ind.finrank_vectorSpan_add_one]
    exact Nat.add_le_add_right ((Submodule.finrank_mono
      (vectorSpan_mono ℝ (sub.trans sdiff_subset))).trans hd) _
  have qp : 0 < (q:ℝ) := by positivity
  have big : ∃ i, 1 ≤ ((q:ℝ)+1)*w i := by
    by_contra! lt
    have bad := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => lt i)
    rw [← Finset.mul_sum,sum,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at bad
    exact bad.not_ge (by exact_mod_cast card)
  obtain ⟨i,hi⟩ := big
  have mem (j : ι) := sub (mem_range_self j)
  obtain ⟨⟨hy,u,eu⟩,hne⟩ := mem i
  have plus : castV x + castV u ∈ K := by
    have t : (q:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq)
    have a := cv hx.1 hy (sub_nonneg.mpr t) (inv_nonneg.mpr qp.le) (sub_add_cancel _ _)
    rw [eu,smul_add,inv_smul_smul₀ qp.ne',← add_assoc,← add_smul,sub_add_cancel,one_smul] at a
    exact a
  let b := fun j => (((q:ℝ)+1)*w j - if j=i then 1 else 0) / q
  have bn (j : ι) (_ : j ∈ Finset.univ) : 0 ≤ b j := by
    apply div_nonneg _ qp.le
    by_cases hji : j=i
    · simpa [hji] using sub_nonneg.mpr hi
    simp [hji,(mul_pos (by positivity : 0 < (q:ℝ)+1) (pos j)).le]
  have bs : ∑ j, b j = 1 := by
    unfold b
    rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,sum]
    simp [qp.ne']
  have minus := cv.sum_mem bn bs (fun j _ => (mem j).1.1)
  have id : ∑ j, b j • z j = castV x - castV u := by
    apply (smul_right_injective _ qp.ne')
    dsimp only; rw [Finset.smul_sum]
    simp_rw [b,smul_smul,mul_div_cancel₀ _ qp.ne',sub_smul,← smul_smul,
      ite_smul,one_smul,zero_smul]
    rw [Finset.sum_sub_distrib,← Finset.smul_sum,eq,Finset.sum_ite_eq',
      eu,add_smul,one_smul,smul_sub]
    simp only [Finset.mem_univ,ite_true]
    abel
  rw [id] at minus
  have hu := hx.2 u plus minus
  exact hne (show z i = castV x by rw [eu,hu]; ext; simp [castV])

theorem vertex (cv : Convex ℝ K) (hx : irreducible K x) (hq : 0 < q)
    (hd : finrank ℝ (vectorSpan ℝ (part K x q)) ≤ q)
    (fin : (part K x q).Finite) :
    castV x ∈ (convexHull ℝ (part K x q)).extremePoints ℝ := by
  rw [← Candidates.prune (fin.isCompact_convexHull ℝ) (convex_convexHull ℝ _) fin
    (subset_convexHull ℝ _) extremePoints_convexHull_subset]
  exact ⟨⟨hx.1,0,by ext; simp [castV]⟩,step cv hx hq hd⟩
def lattice (K : Set (V n)) := castV '' {y : IV n | castV y ∈ K}

lemma part_sub : part K x q ⊆ lattice K := by
  rintro y ⟨hy,u,e⟩
  have h : castV (x+(q:ℤ) • u) = y := by
    rw [e]
    ext
    simp [castV]
  exact ⟨_,show castV (x+(q:ℤ) • u) ∈ K by rwa [h],h⟩

theorem cosets (cv : Convex ℝ K) (fin : (lattice K).Finite)
    (hx : irreducible K x) (hq : 0 < q)
    (dim : finrank ℝ (vectorSpan ℝ (lattice K)) ≤ q) :
    castV x ∈ (convexHull ℝ (part K x q)).extremePoints ℝ :=
  vertex cv hx hq ((Submodule.finrank_mono (vectorSpan_mono ℝ part_sub)).trans dim)
    (fin.subset part_sub)

#print axioms step
#print axioms vertex
#print axioms cosets
end Residue
