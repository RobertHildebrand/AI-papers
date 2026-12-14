import TSP.SmallRows
namespace TSP.Charged
open Improvements20261105 ScoredParameters Finset Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

/-- Sum of positive parts, with the ordinary and two-part packing bounds. -/
def RampBound (k : ℕ) (a M q b μ R : ℝ) : Prop :=
  (∃ n : ℕ, n ≤ k ∧ R ≤ (1+2*μ)*min a (n*M)-n*μ) ∧
  (b < 1 → 1 < a → ∃ i j : ℕ, i+j ≤ k ∧
    R ≤ (1+2*μ)*min a (min (i*M) (1-q) + min (j*M) 1) - (i+j:ℕ)*μ)

def Mix (k : ℕ) (a M q b I : ℝ) : Prop :=
  ∃ R S : ℝ, RampBound k a M q b (1/2) R ∧ RampBound k a M q b (9/20) S ∧
    I ≤ max (24 * min ((k:ℝ)-1) R)
      ((360/19)*min ((k:ℝ)-1) (S-(1-2*(9/20))) + (96/19)*min ((k:ℝ)-1) (massSlope*a-1))

def Pack (k : ℕ) (a M q b : ℝ) : Prop :=
  0 ≤ b ∧ 0 ≤ a ∧ a ≤ k*M ∧
    (b < 1 → 1 < a → ∀ l : ℕ, k = 2*l → q + a ≤ 1 + l*M)

noncomputable def pay (k : ℕ) (U : ℝ) (n : ℕ) (w : ℝ) :=
  min ((localMassSlope k / coefficient k)*((n:ℝ)*U-w)) (massSlope*w)

/-- Split the entries by whether their 9/20 ramp is positive. -/
def Raw (k : ℕ) (a U I : ℝ) : Prop :=
  ∃ (n m : ℕ) (w v : ℝ), n+m=k ∧ w+v=a ∧ 0 ≤ w ∧ w ≤ n*U ∧ 0 ≤ v ∧ v ≤ m*U ∧
    I ≤ (360/19)*((1+2*(9/20))*w-n*(9/20)-(1-2*(9/20))) +
      (96/19)*(pay k U n w + pay k U m v) - 96/19

variable {E : Type} (A : Finset E) (z : E → ℝ)
theorem active_ramp (μ : ℝ) :
    ∃ D ⊆ A, (∑ f ∈ A, incidenceRamp μ (z f)) =
      (1+2*μ)*(∑ f ∈ D,z f) - D.card*μ := by
  let D := A.filter (fun f => 0 < (1+2*μ)*z f-μ)
  refine ⟨D,filter_subset _ _,?_⟩
  have hh : (∑ f ∈ A, incidenceRamp μ (z f)) = ∑ f ∈ D, ((1+2*μ)*z f-μ) := by
    unfold D
    rw [sum_filter]
    apply sum_congr rfl
    intro f _
    unfold incidenceRamp
    split
    · exact max_eq_left (by assumption : 0 < (1+2*μ)*z f-μ).le
    · exact max_eq_right (by linarith)
  rw [hh,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]

variable {M q b I o : ℝ}
theorem pack_of_part (ha : ∀ f ∈ A, 0 ≤ z f ∧ z f ≤ M) (hp : rowPart A z q M b) :
    Pack A.card (∑ f ∈ A,z f) M q b := by
  refine ⟨hp.1,sum_nonneg (fun f hf => (ha f hf).1),?_,fun h h' => (hp.2 h h').1⟩
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=A) (fun f hf => (ha f hf).2)

theorem ramp_of_part (ha : ∀ f ∈ A, 0 ≤ z f ∧ z f ≤ M) (hp : rowPart A z q M b)
    (μ : ℝ) (hμ : 0 ≤ μ) :
    RampBound A.card (∑ f ∈ A,z f) M q b μ (∑ f ∈ A,incidenceRamp μ (z f)) := by
  obtain ⟨D,hD,h⟩ := active_ramp A z μ
  constructor
  · refine ⟨D.card,card_le_card hD,?_⟩
    rw [h]
    refine sub_le_sub (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by linarith only [hμ])) le_rfl
    · exact sum_le_sum_of_subset_of_nonneg hD (fun f hf _ => (ha f hf).1)
    · simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=D) (fun f hf => (ha f (hD hf)).2)
  · intro h1 h2
    simpa only [incidenceRamp, max_comm] using (hp.2 h1 h2).2 μ hμ

theorem mix_of_part (ha : ∀ f ∈ A, 0 ≤ z f ∧ z f ≤ M) (hp : rowPart A z q M b)
    (hI : I ≤ mixedBound A z) : Mix A.card (∑ f ∈ A,z f) M q b I :=
  ⟨_,_,ramp_of_part A z ha hp _ (by norm_num : (0:ℝ) ≤ 1/2),
    ramp_of_part A z ha hp _ (by norm_num : (0:ℝ) ≤ 9/20),hI⟩

theorem raw_of_part (ha : ∀ f ∈ A, 0 ≤ z f ∧ z f ≤ M)
    (hbm : M ≤ benchmark A.card M q o) (hI : I ≤ rawBound A z q o M) :
    Raw A.card (∑ f ∈ A,z f) (benchmark A.card M q o) I := by
  let U := benchmark A.card M q o
  obtain ⟨D,hD,h⟩ := active_ramp A z (9/20)
  have hmass (H : Finset E) (hh : H ⊆ A) :
      0 ≤ (∑ f ∈ H,z f) ∧ (∑ f ∈ H,z f) ≤ H.card*U := by
    refine ⟨sum_nonneg (fun f hf => (ha f (hh hf)).1),?_⟩
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=H) (fun f hf => (ha f (hh hf)).2.trans hbm)
  have hpay (H : Finset E) :
      (∑ f ∈ H,perBackPayment A.card U (z f)) ≤ pay A.card U H.card (∑ f ∈ H,z f) := by
    apply le_min
    · rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, mul_sum]
      exact sum_le_sum (fun _ _ => min_le_left _ _)
    · rw [mul_sum]
      exact sum_le_sum (fun _ _ => min_le_right _ _)
  refine ⟨D.card,(A \ D).card,_,_,(add_comm _ _).trans (card_sdiff_add_card_eq_card hD),
    (add_comm _ _).trans (sum_sdiff hD),(hmass D hD).1,(hmass D hD).2,
    (hmass _ sdiff_subset).1,(hmass _ sdiff_subset).2,?_⟩
  apply hI.trans
  unfold rawBound
  rw [h]
  refine sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))) le_rfl
  exact le_trans (le_of_eq ((add_comm _ _).trans (sum_sdiff hD)).symm) (add_le_add (hpay D) (hpay (A \ D)))
end TSP.Charged
