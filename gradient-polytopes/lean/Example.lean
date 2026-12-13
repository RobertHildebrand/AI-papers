import GmiFacet
namespace Slope
noncomputable section
def innerA := gmi (1/3)
def innerB (x : ℝ) := gmi (2/3) (2*x)
def seed (x : ℝ) := (innerA x + innerB x)/2

theorem lawA : Laws integers (1/3) innerA := gmiLaws (by norm_num) (by norm_num)
theorem lawB : Laws integers (1/3) innerB := by
  have h := gmiLaws (b := 2/3) (by norm_num) (by norm_num)
  refine ⟨fun _ => h.nn _,by simpa [innerB] using h.zero,?_,?_,?_⟩
  · rintro x _ ⟨m,rfl⟩
    unfold innerB
    rw [mul_add, h.per _ _ ⟨2*m,by simp⟩]
  · intro x y; unfold innerB; rw [mul_add]; exact h.sub _ _
  · intro x; unfold innerB; rw [mul_sub,show (2:ℝ)*(1/3)=2/3 by ring]; exact h.symm _

theorem seedLaw : Laws integers (1/3) seed := by
  constructor
  · intro x; exact div_nonneg (add_nonneg (lawA.nn x) (lawB.nn x)) (by norm_num)
  · simp [seed,lawA.zero,lawB.zero]
  · intro x z hz; simp [seed, lawA.per x z hz,lawB.per x z hz]
  · intro x y; unfold seed; linarith [lawA.sub x y,lawB.sub x y]
  · intro x; unfold seed; linarith [lawA.symm x,lawB.symm x]

theorem seedContinuous : Continuous seed :=
  ((gmiContinuous (b := 1/3) (by norm_num) (by norm_num)).add
    ((gmiContinuous (b := 2/3) (by norm_num) (by norm_num)).comp
    (continuous_const.mul continuous_id : Continuous (fun x : ℝ => 2*x)))).div_const 2

theorem nonExtreme : ¬ Extreme integers (1/3) seed := by
  intro h
  obtain ⟨ha,hb⟩ := h.2 innerA innerB lawA.valid lawB.valid (fun _ => rfl)
  have e := congrFun (ha.trans hb.symm) (1/2)
  unfold innerA innerB at e
  rw [rightG (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      show (2:ℝ)*(1/2)=1 by norm_num,rightG (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)] at e
  norm_num at e

theorem exampleFacet :
    MinimalValid integers (1/3) seed ∧ ¬ Extreme integers (1/3) seed ∧
    Facet (integers.prod integers) (1/2+1/3,1/3) (merge (1/3) (1/2) (gmi (1/2)) seed) :=
  ⟨seedLaw.minimal,nonExtreme,gmiOuter (by norm_num) (by norm_num)
    seedLaw.minimal seedContinuous.continuousAt (by norm_num)⟩
end
end Slope
#print axioms Slope.exampleFacet
