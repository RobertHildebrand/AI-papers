import UnionOpt
import Gap

open Set
namespace JointCuts

variable {d : ℕ}

/-- Finite group conditions before dropping the zero coordinate. -/
def groupProfiles (b : ZMod (d+1)) : Set (ZMod (d+1) → ℝ) :=
  {p | p 0 = 0} ∩ {p | ∀ x, 0 ≤ p x} ∩
  {p | ∀ x y, p (x+y) ≤ p x + p y} ∩ {p | ∀ x, p x + p (b-x) = 1}

def groupCuts (b : ZMod (d+1)) : Set (Fin d → ℝ) :=
  (fun p i => p (residue i)) '' groupProfiles b

/-- The half-valued profile supplies a witness for every nonzero right-hand side. -/
theorem groupCuts_nonempty (b : ZMod (d+1)) (hb : b ≠ 0) : (groupCuts b).Nonempty := by
  classical
  let p := fun x : ZMod (d+1) => if x = 0 then (0 : ℝ) else if x = b then 1 else 1/2
  have hz : p 0 = 0 := by simp [p]
  have hu (x) : p x ≤ 1 := by unfold p; split_ifs <;> norm_num
  have hl (x) (h : x ≠ 0) : 1/2 ≤ p x := by simp only [p, ite_eq_right h]; split <;> norm_num
  refine ⟨_,p,⟨⟨⟨hz,?_⟩,?_⟩,?_⟩,rfl⟩
  · intro x; unfold p; split_ifs <;> norm_num
  · intro x y
    by_cases hx : x = 0
    · simp [hx,hz]
    by_cases hy : y = 0
    · simp [hy,hz]
    linarith [hu (x+y), hl x hx, hl y hy]
  · intro x
    by_cases hx : x = 0
    · simp [p,hx,hb]
    by_cases he : x = b
    · simp [p,he,hb]
    have hn : b-x ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    have hne : b-x ≠ b := fun h => hx (by linear_combination -h)
    norm_num [p,hx,he,hn,hne]

set_option maxHeartbeats 600000 in
theorem groupCuts_compact (b : ZMod (d+1)) : IsCompact (groupCuts b) := by
  have hc : IsClosed (groupProfiles b) := by
    unfold groupProfiles
    simp only [Set.ofPred_forall]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
    · exact isClosed_eq (continuous_apply _) continuous_const
    · apply isClosed_iInter
      intro x
      exact isClosed_le continuous_const (continuous_apply x)
    · apply isClosed_iInter
      intro x
      apply isClosed_iInter
      intro y
      exact isClosed_le (continuous_apply (x+y)) ((continuous_apply x).add (continuous_apply y))
    · apply isClosed_iInter
      intro x
      exact isClosed_eq ((continuous_apply x).add (continuous_apply (b-x))) continuous_const
  have sub : groupProfiles b ⊆ Icc 0 1 := by
    intro p h
    refine ⟨h.1.1.2, fun x => ?_⟩
    change p x ≤ 1
    linarith [h.2 x, h.1.1.2 (b-x)]
  exact (isCompact_Icc.of_isClosed_subset hc sub).image
    (continuous_pi fun i => continuous_apply (residue i))

theorem groupCuts_positive [Fact (d+1).Prime] (b : ZMod (d+1)) (hb : b ≠ 0) :
    ∀ a ∈ groupCuts b, ∀ i, 0 < a i := by
  rintro _ ⟨p,hp,rfl⟩ i
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have h := uniform_positivity_minimal_conditions (d+1) b (residue i) hb (residue_ne i)
    p hp.1.1.1 hp.1.1.2 hp.1.2 hp.2
  simp only [Nat.add_sub_cancel] at h
  exact lt_of_lt_of_le (by positivity) h

/-- The prime group extreme optimum, in nonzero residue coordinates. -/
theorem prime_extreme_optimum (k : ℕ) [NeZero k] [Fact (d+1).Prime]
    (b : ZMod (d+1)) (hb : b ≠ 0) :
    ∃ A : Fin k → Fin d → ℝ, (∀ i, A i ∈ extremePoints ℝ (groupCuts b)) ∧
      ∀ B : Fin k → Fin d → ℝ, (∀ i, B i ∈ groupCuts b) → unionScore B ≤ unionScore A :=
  extreme_union_optimum k d _ (groupCuts_nonempty b hb) (groupCuts_compact b) (groupCuts_positive b hb)

end JointCuts
