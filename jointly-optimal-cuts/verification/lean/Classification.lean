import Rigidity
import GroupOpt

open Set Function MeasureTheory
namespace JointCuts

theorem unionScore_perm {k d : ℕ} (A : Fin k → Fin d → ℝ) (σ : Equiv.Perm (Fin k)) :
    unionScore (A ∘ σ) = unionScore A := by
  unfold unionScore
  exact congrArg volume.real (σ.surjective.iUnion_comp (fun i => cutRegion (A i)))

/-- A strict classification among extreme tuples transfers to the entire
compact positive family, including competitors with repeated entries. -/
theorem compact_union_classification {k d : ℕ} [NeZero k] (P : Set (Fin d → ℝ))
    (hc : IsCompact P) (hp : ∀ x ∈ P, ∀ j, 0 < x j)
    (C : Fin k → Fin d → ℝ) (hC : ∀ i, C i ∈ P)
    (hv : ∀ V : Fin k → Fin d → ℝ, (∀ i, V i ∈ extremePoints ℝ P) →
      unionScore C ≤ unionScore V → ∃ σ : Equiv.Perm (Fin k), V = C ∘ σ)
    (A : Fin k → Fin d → ℝ) (hA : ∀ i, A i ∈ P) :
    unionScore A ≤ unionScore C ∧
      (unionScore A = unionScore C ↔ ∃ σ : Equiv.Perm (Fin k), A = C ∘ σ) := by
  obtain ⟨V,hV,hbest⟩ := extreme_union_optimum k d P ⟨C 0,hC 0⟩ hc hp
  obtain ⟨σ,hσ⟩ := hv V hV (hbest C hC)
  have heq : unionScore V = unionScore C := by rw [hσ,unionScore_perm]
  refine ⟨(hbest A hA).trans_eq heq, ?_, ?_⟩
  · intro ha
    apply hv A _ ha.ge
    apply union_sum_rigidity P hc hp A hA
      (fun B hB => (hbest B hB).trans_eq (heq.trans ha.symm)) (∑ i, C i)
    intro B hB hb
    obtain ⟨τ,rfl⟩ := hv B hB (hb.trans ha).ge
    exact Equiv.sum_comp τ C
  · rintro ⟨τ,rfl⟩
    exact unionScore_perm C τ

/-- The only competitor comparisons still needed are among extreme tuples. -/
theorem prime_union_classification {k d : ℕ} [NeZero k] [Fact (d+1).Prime]
    (b : ZMod (d+1)) (hb : b ≠ 0)
    (C : Fin k → Fin d → ℝ) (hC : ∀ i, C i ∈ groupCuts b)
    (hv : ∀ V : Fin k → Fin d → ℝ, (∀ i, V i ∈ extremePoints ℝ (groupCuts b)) →
      unionScore C ≤ unionScore V → ∃ σ : Equiv.Perm (Fin k), V = C ∘ σ)
    (A : Fin k → Fin d → ℝ) (hA : ∀ i, A i ∈ groupCuts b) :
    unionScore A ≤ unionScore C ∧
      (unionScore A = unionScore C ↔ ∃ σ : Equiv.Perm (Fin k), A = C ∘ σ) :=
  compact_union_classification _ (groupCuts_compact b) (groupCuts_positive b hb) C hC hv A hA

end JointCuts
