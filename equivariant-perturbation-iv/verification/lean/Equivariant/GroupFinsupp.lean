import Equivariant.GroupProblem

namespace Equivariant

lemma finsupp_multiset_evaluation {G E : Type*} [AddCommMonoid E]
    (y : G →₀ ℕ) (π : G → E) :
    (y.toMultiset.map π).sum=y.sum (fun x n => n • π x) := by
  rw [Finsupp.toMultiset_map,Finsupp.sum_toMultiset]
  exact Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_nsmul])

variable {G : Type*} [AddCommGroup G]

/-- Every nonnegative integer vector has a list representation preserving
both its group sum and every coefficient evaluation. -/
theorem finsupp_list_representation (y : G →₀ ℕ) :
    ∃ xs : List G, xs.sum=y.sum (fun x n => n • x) ∧
      ∀ π : G → ℝ, groupEvaluation xs π=y.sum (fun x n => (n:ℝ)*π x) := by
  let xs := y.toMultiset.toList
  have hxs : (xs : Multiset G)=y.toMultiset := Multiset.coe_toList _
  refine ⟨xs,?_,?_⟩
  · have h := congrArg Multiset.sum hxs
    simpa using h
  · intro π
    have h := congrArg (fun s : Multiset G => (s.map π).sum) hxs
    rw [finsupp_multiset_evaluation] at h
    simpa [groupEvaluation_eq_sum,nsmul_eq_mul] using h

/-- Conversely, multiplicities recover a finitely supported integer vector
from a list, including when several listed arguments coincide. -/
theorem list_finsupp_representation (xs : List G) :
    ∃ y : G →₀ ℕ, xs.sum=y.sum (fun x n => n • x) ∧
      ∀ π : G → ℝ, groupEvaluation xs π=y.sum (fun x n => (n:ℝ)*π x) := by
  classical
  let y := (xs : Multiset G).toFinsupp
  have hxs : (xs : Multiset G)=y.toMultiset := (Multiset.toFinsupp_toMultiset _).symm
  refine ⟨y,?_,?_⟩
  · have h := congrArg Multiset.sum hxs
    simpa using h
  · intro π
    have h := congrArg (fun s : Multiset G => (s.map π).sum) hxs
    rw [finsupp_multiset_evaluation] at h
    simpa [groupEvaluation_eq_sum,nsmul_eq_mul] using h

/-- The formal definition agrees exactly with the paper's finitely
supported nonnegative integer-vector definition, not just a restricted
family of test inequalities. -/
theorem groupValid_finsupp_iff (f : G) (π : G → ℝ) :
    GroupValid f π ↔ (∀ x, 0 ≤ π x) ∧
      ∀ y : G →₀ ℕ, y.sum (fun x n => n • x)=f →
        1 ≤ y.sum (fun x n => (n:ℝ)*π x) := by
  constructor
  · rintro ⟨hn,hv⟩
    refine ⟨hn,?_⟩
    intro y hy
    obtain ⟨xs,hxs,heval⟩ := finsupp_list_representation y
    rw [←heval π]
    exact hv xs (hxs.trans hy)
  · rintro ⟨hn,hv⟩
    refine ⟨hn,?_⟩
    intro xs hxs
    obtain ⟨y,hy,heval⟩ := list_finsupp_representation xs
    rw [heval π]
    exact hv y (hy.symm.trans hxs)

end Equivariant
