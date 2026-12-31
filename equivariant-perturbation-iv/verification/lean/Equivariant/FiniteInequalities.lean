import Mathlib

namespace Equivariant

/-- A single positive perturbation size controls finitely many slacks.
At a zero slack the perturbation must vanish; elsewhere no lower bound on
the positive slack is assumed. -/
lemma finite_slack_control {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hz : ∀ i ∈ s, a i=0 → b i=0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε*|b i| ≤ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih =>
    have has : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hzs : ∀ j ∈ s, a j=0 → b j=0 := fun j hj => hz j (Finset.mem_insert_of_mem hj)
    obtain ⟨ε,hε,hεb⟩ := ih has hzs
    have hd : ∃ δ : ℝ, 0 < δ ∧ δ*|b i| ≤ a i := by
      by_cases h0 : a i=0
      · refine ⟨1,by norm_num,?_⟩
        simp [h0,hz i (Finset.mem_insert_self _ _) h0]
      · have hpos : 0 < a i := lt_of_le_of_ne (ha i (Finset.mem_insert_self _ _)) (Ne.symm h0)
        have hden : 0 < |b i|+1 := by positivity
        refine ⟨a i/(|b i|+1),div_pos hpos hden,?_⟩
        have he : a i/(|b i|+1)*(|b i|+1)=a i := div_mul_cancel₀ _ (ne_of_gt hden)
        have hδ : 0 ≤ a i/(|b i|+1) := (div_pos hpos hden).le
        nlinarith
    obtain ⟨δ,hδ,hδb⟩ := hd
    refine ⟨min ε δ,lt_min hε hδ,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (mul_le_mul_of_nonneg_right (min_le_right ε δ) (abs_nonneg _)).trans hδb
    · exact (mul_le_mul_of_nonneg_right (min_le_left ε δ) (abs_nonneg _)).trans (hεb j hj)

variable {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- Feasibility for linear equalities and finitely many linear inequalities. -/
def LinearFeasible (B : E →ₗ[ℝ] F) (c : F) (A : ι → E →ₗ[ℝ] ℝ)
    (b : ι → ℝ) (x : E) : Prop := B x=c ∧ ∀ i, A i x ≤ b i

/-- The midpoint formulation of extremality; y+z=2x avoids division in E. -/
def MidpointExtreme (P : E → Prop) (x : E) : Prop :=
  ∀ y z, P y → P z → y+z=x+x → y=x ∧ z=x

/-- The active-constraint criterion, proved without a polyhedral library.
It works in arbitrary real vector spaces as long as there are finitely many
inequalities. The equality target may be infinite-dimensional. -/
theorem finite_active_constraint_criterion [Fintype ι]
    (B : E →ₗ[ℝ] F) (c : F) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (x : E) (hx : LinearFeasible B c A b x) :
    MidpointExtreme (LinearFeasible B c A b) x ↔
      ∀ d : E, B d=0 → (∀ i, A i x=b i → A i d=0) → d=0 := by
  classical
  constructor
  · intro he d hBd hAd
    obtain ⟨ε,hε,hbound⟩ := finite_slack_control Finset.univ
      (fun i => b i-A i x) (fun i => A i d)
      (fun i _ => sub_nonneg.mpr (hx.2 i))
      (fun i _ hi => hAd i (by linarith))
    have hplus : LinearFeasible B c A b (x+ε • d) := by
      constructor
      · simp [map_add,map_smul,hBd,hx.1]
      · intro i
        have h := hbound i (Finset.mem_univ i)
        have hd := le_abs_self (A i d)
        simp only [map_add,map_smul,smul_eq_mul]
        nlinarith
    have hminus : LinearFeasible B c A b (x-ε • d) := by
      constructor
      · simp [map_sub,map_smul,hBd,hx.1]
      · intro i
        have h := hbound i (Finset.mem_univ i)
        have hd := neg_abs_le (A i d)
        simp only [map_sub,map_smul,smul_eq_mul]
        nlinarith
    have hy := (he _ _ hplus hminus (by abel)).1
    have hsmul : ε • d=0 := by
      have h : x+ε • d=x+0 := by simpa using hy
      exact add_left_cancel h
    exact (smul_eq_zero.mp hsmul).resolve_left (ne_of_gt hε)
  · intro hkernel y z hy hz hmid
    have hB : B (y-x)=0 := by rw [map_sub,hy.1,hx.1,sub_self]
    have hA : ∀ i, A i x=b i → A i (y-x)=0 := by
      intro i hi
      have he := congrArg (A i) hmid
      simp only [map_add] at he
      rw [map_sub]
      linarith [hy.2 i,hz.2 i]
    have hyx : y=x := sub_eq_zero.mp (hkernel (y-x) hB hA)
    refine ⟨hyx,?_⟩
    rw [hyx] at hmid
    exact add_left_cancel hmid

end Equivariant
