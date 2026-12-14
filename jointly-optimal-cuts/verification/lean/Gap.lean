import StandardInputs
import FiniteGeometry

open MeasureTheory Set
namespace JointCuts
noncomputable section

variable {d : ℕ}

def residue (i : Fin d) : ZMod (d+1) := ↑(i.val+1 : ℕ)

theorem residue_ne (i : Fin d) : residue i ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  simp only [residue, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt), ZMod.val_zero] at this
  omega

theorem inverse_residues [Fact (d+1).Prime] :
    ∃ r : Equiv.Perm (Fin d), ∀ i, residue (r i) * residue i = -1 := by
  have inj : Function.Injective (@residue d) := by
    intro i j h
    have t := congrArg ZMod.val h
    simp only [residue, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt),
      Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)] at t
    exact Fin.ext (by omega)
  have ex (i : Fin d) : ∃ j : Fin d, residue j * residue i = -1 := by
    let z := -(residue i)⁻¹
    have hn : z.val ≠ 0 := mt (ZMod.val_eq_zero z).mp (neg_ne_zero.mpr (inv_ne_zero (residue_ne i)))
    have ht := z.val_lt
    refine ⟨⟨z.val-1, by omega⟩, ?_⟩
    change ((↑(z.val-1+1 : ℕ) : ZMod (d+1)) * residue i) = -1
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
    simp [z, residue_ne i]
  choose r hr using ex
  have h : Function.Involutive r := by
    intro i
    apply inj
    apply mul_right_cancel₀ (residue_ne (r i))
    rw [hr, mul_comm, hr]
  exact ⟨h.toPerm, hr⟩

def gapCost (j : Fin d) (x : Fin d → ℝ) : ℝ :=
  ∑ i, (if i = j then 1 else (d : ℝ)) * x i

def groupFeasible (x : Fin d → ℕ) : Prop :=
  ∑ i, (x i : ZMod (d+1)) * residue i = -1

theorem integer_gap_optimum [Fact (d+1).Prime] (j k : Fin d)
    (hk : residue k * residue j = -1) :
    IsLeast ((fun x : Fin d → ℕ => gapCost j (fun i => ↑(x i))) '' {x | groupFeasible x})
      ((k.val+1 : ℕ) : ℝ) := by
  constructor
  · refine ⟨fun i => if i = j then k.val+1 else 0, ?_, ?_⟩
    · change groupFeasible _
      unfold groupFeasible
      rw [Finset.sum_eq_single j]
      · simpa [residue] using hk
      · intro i _ hi; simp [hi]
      · simp
    · simp [gapCost, ite_mul, mul_ite]
  rintro _ ⟨x, hx, rfl⟩
  change groupFeasible x at hx
  unfold groupFeasible at hx
  have hn (i : Fin d) (_ : i ∈ Finset.univ) :
      0 ≤ (if i = j then 1 else (d : ℝ)) * (x i : ℝ) := by split <;> positivity
  by_cases h : ∀ i, i ≠ j → x i = 0
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [h i hi]) (by simp)] at hx
    have hh := congrArg ZMod.val (mul_right_cancel₀ (residue_ne j) (hk.trans hx.symm))
    simp only [residue, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.succ_lt_succ k.isLt)] at hh
    apply le_trans _ (Finset.single_le_sum hn (Finset.mem_univ j))
    simp only [ite_true, one_mul]
    exact_mod_cast hh.trans_le (Nat.mod_le _ _)
  · push Not at h
    obtain ⟨i, hi, hp⟩ := h
    apply le_trans _ (Finset.single_le_sum hn (Finset.mem_univ i))
    rw [ite_eq_right hi]
    exact_mod_cast (show k.val+1 ≤ d * x i from
      le_trans k.isLt (Nat.le_mul_of_pos_right d (by omega)))

variable {ι : Type*}

def lpFeasible (A : ι → Fin d → ℝ) (x : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ s, 1 ≤ ∑ i, A s i * x i

theorem lp_gap_optimum (A : ι → Fin d → ℝ) (j : Fin d) (a : ℝ)
    (ha : IsLeast (Set.range (fun s => A s j)) a)
    (hl : 1 / (d : ℝ) ≤ a) (hu : ∀ s i, A s i ≤ 1) :
    IsLeast (gapCost j '' {x | lpFeasible A x}) (1/a) := by
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  have hd' : 0 < (d : ℝ) := by positivity
  have hp : 0 < a := lt_of_lt_of_le (by positivity) hl
  constructor
  · refine ⟨fun i => if i = j then 1/a else 0, ?_, ?_⟩
    · refine ⟨fun i => by dsimp; split <;> positivity, fun s => ?_⟩
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hp, one_mul]
      exact ha.2 ⟨s,rfl⟩
    · simp [gapCost, mul_ite]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs⟩ := ha.1
  apply (div_le_iff₀' hp).mpr
  apply (hx.2 s).trans
  unfold gapCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hx.1 i)
  split
  · subst i; exact le_of_eq (hs.trans (mul_one a).symm)
  · exact (hu s i).trans ((div_le_iff₀ hd').mp hl)

theorem gap_product (a : Fin d → ℝ) (r : Equiv.Perm (Fin d)) :
    (∏ j, (1/a j) / ((↑((r j).val+1 : ℕ)) : ℝ)) =
    1/((d.factorial : ℝ) * ∏ j, a j) := by
  have he : (∏ j, ((↑((r j).val+1 : ℕ)) : ℝ)) = (d.factorial : ℝ) := by
    rw [Equiv.prod_comp r (fun i : Fin d => ((↑(i.val+1 : ℕ)) : ℝ)),
      Fin.prod_univ_eq_prod_range (fun i => ((↑(i+1 : ℕ)) : ℝ))]
    exact_mod_cast Finset.prod_range_add_one_eq_factorial d
  rw [Finset.prod_div_distrib, he, Finset.prod_div_distrib, Finset.prod_const_one,
    div_div, mul_comm (∏ j, a j)]

/-- Construct both optima and bound union volume by the product of gap fractions.
The entry bounds follow from the minimal-function conditions. -/
theorem gap_closure [Fact (d+1).Prime] [Fintype ι] [Nonempty ι]
    (A : ι → Fin d → ℝ) (hl : ∀ s i, 1 / (d : ℝ) ≤ A s i)
    (hu : ∀ s i, A s i ≤ 1) :
    ∃ L I : Fin d → ℝ,
      (∀ j, IsLeast (gapCost j '' {x | lpFeasible A x}) (L j)) ∧
      (∀ j, IsLeast ((fun x : Fin d → ℕ => gapCost j (fun i => ↑(x i))) ''
        {x | groupFeasible x}) (I j)) ∧
      (∀ s, volume.real (cutRegion (A s)) ≤ volume.real (⋃ t, cutRegion (A t))) ∧
      volume.real (⋃ t, cutRegion (A t)) ≤ ∏ j, L j / I j := by
  classical
  have hd : 0 < d := by have := (Fact.out : (d+1).Prime).two_le; omega
  obtain ⟨r, hr⟩ := inverse_residues (d := d)
  have ex (i : Fin d) : ∃ x, IsLeast (Set.range (fun s => A s i)) x := by
    obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ (fun t => A t i) Finset.univ_nonempty
    exact ⟨A s i, ⟨s,rfl⟩, by rintro _ ⟨t,rfl⟩; exact hs t (Finset.mem_univ _)⟩
  choose a ha using ex
  have low (i : Fin d) : 1 / (d : ℝ) ≤ a i := by
    obtain ⟨s, hs⟩ := (ha i).1
    exact (hl s i).trans_eq hs
  have sub : (⋃ t, cutRegion (A t)) ⊆ cutRegion a := by
    intro x hx
    obtain ⟨t,ht⟩ := mem_iUnion.mp hx
    exact ⟨ht.1, le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ((ha i).2 ⟨t,rfl⟩) (ht.1 i)) ht.2⟩
  have hf := cutRegion_finite d a (1/d) (by positivity) low
  refine ⟨fun i => 1/a i, fun i => ↑((r i).val+1 : ℕ),
    fun j => lp_gap_optimum A j _ (ha j) (low j) hu,
    fun j => integer_gap_optimum j _ (hr j), fun s => ?_, ?_⟩
  · exact measureReal_mono (subset_iUnion (fun t => cutRegion (A t)) s)
      (ne_top_of_le_ne_top hf (measure_mono sub))
  · rw [gap_product a r, ← simplex_volume d a (fun i => lt_of_lt_of_le (by positivity) (low i))]
    exact measureReal_mono sub hf

/-- The two coefficient bounds needed by the LP proof, from group conditions. -/
theorem gap_entry_bounds [Fact (d+1).Prime] (p : ZMod (d+1) → ℝ)
    (hz : p 0 = 0) (hn : ∀ x, 0 ≤ p x) (hs : ∀ x y, p (x+y) ≤ p x + p y)
    (hsym : ∀ x, p x + p (-1-x) = 1) (i : Fin d) :
    1 / (d : ℝ) ≤ p (residue i) ∧ p (residue i) ≤ 1 := by
  constructor
  · simpa using uniform_positivity_minimal_conditions (d+1) (-1) (residue i)
      (neg_ne_zero.mpr one_ne_zero) (residue_ne i) p hz hn hs hsym
  · linarith [hsym (residue i), hn (-1-residue i)]

theorem single_gap_identity [Fact (d+1).Prime] (a : Fin d → ℝ)
    (hl : ∀ i, 1 / (d : ℝ) ≤ a i) (hu : ∀ i, a i ≤ 1) :
    ∃ L I : Fin d → ℝ,
      (∀ j, IsLeast (gapCost j '' {x | lpFeasible (fun _ : Unit => a) x}) (L j)) ∧
      (∀ j, IsLeast ((fun x : Fin d → ℕ => gapCost j (fun i => ↑(x i))) ''
        {x | groupFeasible x}) (I j)) ∧
      volume.real (cutRegion a) = ∏ j, L j / I j := by
  obtain ⟨r, hr⟩ := inverse_residues (d := d)
  have hd : 0 < d := by have := (Fact.out : (d+1).Prime).two_le; omega
  refine ⟨fun i => 1/a i, fun i => ↑((r i).val+1 : ℕ), fun j => ?_,
    fun j => integer_gap_optimum j _ (hr j), ?_⟩
  · apply lp_gap_optimum _ _ _ _ (hl j) (fun _ => hu)
    exact ⟨⟨(),rfl⟩, by rintro _ ⟨_,rfl⟩; exact le_rfl⟩
  · rw [gap_product a r, simplex_volume d a (fun i => lt_of_lt_of_le (by positivity) (hl i))]

end
end JointCuts
