import Classification
import Multipliers

open Set MeasureTheory
namespace JointCuts
noncomputable section

def fiveRow (s : ℝ) : Fin 4 → ℝ := ![s, 1/2, 1-s, 1]

def fiveProfile (s : ℝ) (x : ZMod 5) : ℝ :=
  ![0, s, 1/2, 1-s, 1] (⟨x.val, x.val_lt⟩ : Fin 5)

theorem five_row_feasible {s : ℝ} (hl : 1/4 ≤ s) (hu : s ≤ 2/3) :
    fiveRow s ∈ groupCuts (4 : ZMod (4+1)) := by
  have all (x : ZMod 5) : ∃ i : Fin 5, x = (i.val : ZMod 5) :=
    ⟨⟨x.val,x.val_lt⟩,(ZMod.natCast_zmod_val x).symm⟩
  refine ⟨fiveProfile s, ⟨⟨⟨rfl,?_⟩,?_⟩,?_⟩,?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := all x
    fin_cases i
    · change 0 ≤ (0 : ℝ); linarith
    · change 0 ≤ s; linarith
    · change 0 ≤ (1/2); linarith
    · change 0 ≤ (1-s); linarith
    · change 0 ≤ 1; linarith
  · intro x y
    obtain ⟨i,rfl⟩ := all x
    obtain ⟨j,rfl⟩ := all y
    fin_cases i <;> fin_cases j
    · change (0 : ℝ) ≤ (0 : ℝ) + (0 : ℝ); linarith
    · change s ≤ (0 : ℝ) + s; linarith
    · change (1/2) ≤ (0 : ℝ) + (1/2); linarith
    · change (1-s) ≤ (0 : ℝ) + (1-s); linarith
    · change 1 ≤ (0 : ℝ) + 1; linarith
    · change s ≤ s + (0 : ℝ); linarith
    · change (1/2) ≤ s + s; linarith
    · change (1-s) ≤ s + (1/2); linarith
    · change 1 ≤ s + (1-s); linarith
    · change (0 : ℝ) ≤ s + 1; linarith
    · change (1/2) ≤ (1/2) + (0 : ℝ); linarith
    · change (1-s) ≤ (1/2) + s; linarith
    · change 1 ≤ (1/2) + (1/2); linarith
    · change (0 : ℝ) ≤ (1/2) + (1-s); linarith
    · change s ≤ (1/2) + 1; linarith
    · change (1-s) ≤ (1-s) + (0 : ℝ); linarith
    · change 1 ≤ (1-s) + s; linarith
    · change (0 : ℝ) ≤ (1-s) + (1/2); linarith
    · change s ≤ (1-s) + (1-s); linarith
    · change (1/2) ≤ (1-s) + 1; linarith
    · change 1 ≤ 1 + (0 : ℝ); linarith
    · change (0 : ℝ) ≤ 1 + s; linarith
    · change s ≤ 1 + (1/2); linarith
    · change (1/2) ≤ 1 + (1-s); linarith
    · change (1-s) ≤ 1 + 1; linarith
  · intro x
    obtain ⟨i,rfl⟩ := all x
    fin_cases i
    · change (0 : ℝ) + 1 = 1; linarith
    · change s + (1-s) = 1; linarith
    · change (1/2) + (1/2) = 1; linarith
    · change (1-s) + s = 1; linarith
    · change 1 + (0 : ℝ) = 1; linarith
  · funext i
    fin_cases i <;> rfl

theorem five_row_complete {a : Fin 4 → ℝ} (ha : a ∈ groupCuts (4 : ZMod (4+1))) :
    1/4 ≤ a 0 ∧ a 0 ≤ 2/3 ∧ a = fiveRow (a 0) := by
  obtain ⟨p,hp,rfl⟩ := ha
  have hz : p 0 = 0 := hp.1.1.1
  have h4 : p 0 + p 4 = 1 := hp.2 0
  have h13 : p 1 + p 3 = 1 := hp.2 1
  have h22 : p 2 + p 2 = 1 := hp.2 2
  have h11 : p 2 ≤ p 1 + p 1 := hp.1.2 1 1
  have h33 : p 1 ≤ p 3 + p 3 := hp.1.2 3 3
  change 1/4 ≤ p 1 ∧ p 1 ≤ 2/3 ∧ _ = fiveRow (p 1)
  refine ⟨by linarith,by linarith,?_⟩
  funext i
  fin_cases i
  · rfl
  · change p 2 = 1/2; linarith
  · change p 3 = 1-p 1; linarith
  · change p 4 = 1; linarith

theorem five_multipliers :
    multiplierCut 4 0 = fiveRow (1/4) ∧ multiplierCut 3 1 = fiveRow (2/3) ∧
    multiplierCut 2 2 = fiveRow (2/3) := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i
  · change rampAt 4 0 1 = 1/4; norm_num [rampAt]
  · change rampAt 4 0 2 = 1/2; norm_num [rampAt]
  · change rampAt 4 0 3 = 1-(1/4); norm_num [rampAt]
  · change rampAt 4 0 4 = 1; norm_num [rampAt]
  · change rampAt 3 1 2 = 2/3; norm_num [rampAt]
  · change rampAt 3 1 4 = 1/2; norm_num [rampAt]
  · change rampAt 3 1 1 = 1-(2/3); norm_num [rampAt]
  · change rampAt 3 1 3 = 1; norm_num [rampAt]
  · change rampAt 2 2 3 = 2/3; norm_num [rampAt]
  · change rampAt 2 2 1 = 1/2; norm_num [rampAt]
  · change rampAt 2 2 4 = 1-(2/3); norm_num [rampAt]
  · change rampAt 2 2 2 = 1; norm_num [rampAt]


def fiveLeft (s : ℝ) := cutRegion (fiveRow s) ∩ {z | z 2 ≤ z 0}

theorem five_left_measurable (s : ℝ) : MeasurableSet (fiveLeft s) :=
  (cutRegion_measurable 4 _).inter (isClosed_le (continuous_apply 2) (continuous_apply 0)).measurableSet

/-- On z₁ ≥ z₃, subtracting z₃ from z₁ replaces the third coefficient by one. -/
theorem five_left_volume {s : ℝ} (hs : 0 < s) :
    volume.real (fiveLeft s) = 1/(12*s) := by
  let f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  let v : Fin 4 → ℝ := ![-1,0,0,0]
  let L := LinearMap.transvection f v
  have hd : L.det = 1 := by
    unfold L
    rw [LinearMap.transvection.det,
      show f v = 0 by rfl, add_zero]
  let c : Fin 4 → ℝ := ![s,1/2,1,1]
  have hc : ∀ i, 0 < c i := by intro i; fin_cases i <;> norm_num [c,hs]
  have eq : fiveLeft s = L ⁻¹' cutRegion c := by
    ext z
    have h0 : L z 0 = z 0 - z 2 := by
      change z 0 + z 2 * (-1) = _
      ring
    have h1 : L z 1 = z 1 := by change z 1 + z 2 * 0 = _; ring
    have h2 : L z 2 = z 2 := by change z 2 + z 2 * 0 = _; ring
    have h3 : L z 3 = z 3 := by change z 3 + z 2 * 0 = _; ring
    simp only [fiveLeft, cutRegion, mem_inter_iff, mem_preimage, mem_ofPred_eq,
      Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.sum_univ_four]
    change (((0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3 ∧ True) ∧
      s*z 0 + 1/2*z 1 + (1-s)*z 2 + 1*z 3 ≤ 1) ∧ z 2 ≤ z 0) ↔
      ((0 ≤ L z 0 ∧ 0 ≤ L z 1 ∧ 0 ≤ L z 2 ∧ 0 ≤ L z 3 ∧ True) ∧
      s*L z 0 + 1/2*L z 1 + 1*L z 2 + 1*L z 3 ≤ 1)
    rw [h0,h1,h2,h3]
    constructor
    · rintro ⟨⟨⟨_,a,b,c,_⟩,h⟩,g⟩
      exact ⟨⟨sub_nonneg.mpr g,a,b,c,trivial⟩,by linarith⟩
    · rintro ⟨⟨g,a,b,c,_⟩,h⟩
      exact ⟨⟨⟨by linarith,a,b,c,trivial⟩,by linarith⟩,by linarith⟩
  have hv : volume (fiveLeft s) = volume (cutRegion c) := by
    rw [eq, Measure.addHaar_preimage_linearMap volume (show L.det ≠ 0 by rw [hd]; norm_num),hd]
    simp
  rw [show volume.real (fiveLeft s) = volume.real (cutRegion c) by rw [measureReal_def,hv]; rfl,
    simplex_volume 4 c hc, Fin.prod_univ_four]
  change 1/((↑(Nat.factorial 4) : ℝ) * (s * (1/2) * 1 * 1)) = _
  norm_num [Nat.factorial]
  ring

theorem five_row_volume {s : ℝ} (hl : 1/4 ≤ s) (hu : s ≤ 2/3) :
    volume.real (cutRegion (fiveRow s)) = 1/(12*s*(1-s)) := by
  have h : ∀ i, 0 < fiveRow s i := by
    intro i; fin_cases i <;> norm_num [fiveRow] <;> linarith
  rw [simplex_volume 4 _ h, Fin.prod_univ_four]
  change 1/((↑(Nat.factorial 4) : ℝ) * (s * (1/2) * (1-s) * 1)) = _
  norm_num [Nat.factorial]
  ring

theorem five_row_finite {s : ℝ} (hl : 1/4 ≤ s) (hu : s ≤ 2/3) :
    volume (cutRegion (fiveRow s)) ≠ ⊤ := by
  apply cutRegion_finite 4 _ (1/4) (by norm_num)
  intro i; fin_cases i <;> norm_num [fiveRow] <;> linarith

/-- The two half-spaces choose opposite endpoints of the selected interval. -/
theorem five_union_split {k : ℕ} (A : Fin k → Fin 4 → ℝ)
    (ha : ∀ i, A i ∈ groupCuts (4 : ZMod (4+1))) (l u : Fin k)
    (hl : ∀ i, A l 0 ≤ A i 0) (hu : ∀ i, A i 0 ≤ A u 0) :
    (⋃ i, cutRegion (A i)) = fiveLeft (A l 0) ∪
      (cutRegion (fiveRow (A u 0)) \ fiveLeft (A u 0)) := by
  have he (i) := (five_row_complete (ha i)).2.2
  have dot (i) (z : Fin 4 → ℝ) :
      (∑ j, fiveRow (A i 0) j * z j) =
        A i 0 * z 0 + 1/2*z 1 + (1-A i 0)*z 2 + 1*z 3 := Fin.sum_univ_four _
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [he i] at hi
    have h := hi.2
    rw [dot] at h
    by_cases hc : z 2 ≤ z 0
    · refine Or.inl ⟨⟨hi.1,?_⟩,hc⟩
      rw [dot]
      linarith [mul_nonneg (sub_nonneg.mpr (hl i)) (sub_nonneg.mpr hc)]
    · refine Or.inr ⟨⟨hi.1,?_⟩,fun hz => hc hz.2⟩
      rw [dot]
      linarith [mul_nonneg (sub_nonneg.mpr (hu i)) (sub_nonneg.mpr (le_of_not_ge hc))]
  · rintro (h|h)
    · exact mem_iUnion.mpr ⟨l, by rw [he l]; exact h.1⟩
    · exact mem_iUnion.mpr ⟨u, by rw [he u]; exact h.1⟩

theorem five_union_volume {k : ℕ} (A : Fin k → Fin 4 → ℝ)
    (ha : ∀ i, A i ∈ groupCuts (4 : ZMod (4+1))) (l u : Fin k)
    (hl : ∀ i, A l 0 ≤ A i 0) (hu : ∀ i, A i 0 ≤ A u 0) :
    unionScore A = 1/(12*A l 0) + 1/(12*(1-A u 0)) := by
  obtain ⟨ll,lh,_⟩ := five_row_complete (ha l)
  obtain ⟨ul,uh,_⟩ := five_row_complete (ha u)
  have hf := five_row_finite ul uh
  have sub (s) : fiveLeft s ⊆ cutRegion (fiveRow s) := inter_subset_left
  have hd : Disjoint (fiveLeft (A l 0)) (cutRegion (fiveRow (A u 0)) \ fiveLeft (A u 0)) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2 ⟨hy.1,hx.2⟩
  have hp : 0 < A u 0 := by linarith
  have hq : 0 < 1-A u 0 := by linarith
  rw [unionScore, five_union_split A ha l u hl hu,
      measureReal_union hd ((cutRegion_measurable 4 _).diff (five_left_measurable _))
        (measure_ne_top_of_subset (sub _) (five_row_finite ll lh))
        (measure_ne_top_of_subset sdiff_subset hf),
      measureReal_sdiff (sub _) (five_left_measurable _) hf,
      five_left_volume (by linarith : 0 < A l 0), five_left_volume hp, five_row_volume ul uh]
  congr 1
  field_simp
  ring


/-- Exact equality criterion, including repetitions, for every positive budget. -/
theorem five_optimal_iff {k : ℕ} [NeZero k] (A : Fin k → Fin 4 → ℝ)
    (ha : ∀ i, A i ∈ groupCuts (4 : ZMod (4+1))) :
    unionScore A ≤ 7/12 ∧ (unionScore A = 7/12 ↔
      multiplierCut 4 0 ∈ range A ∧ multiplierCut 3 1 ∈ range A) := by
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image Finset.univ (fun i => A i 0) Finset.univ_nonempty
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ (fun i => A i 0) Finset.univ_nonempty
  have lo (i) : A l 0 ≤ A i 0 := hl i (Finset.mem_univ _)
  have up (i) : A i 0 ≤ A u 0 := hu i (Finset.mem_univ _)
  have h1 := (five_row_complete (ha l)).1
  have h2 := (five_row_complete (ha u)).2.1
  have lp : 0 < 12 * A l 0 := by linarith
  have upos : 0 < 12 * (1-A u 0) := by linarith
  have b1 : 1/(12*A l 0) ≤ 1/3 := (div_le_iff₀ lp).mpr (by linarith)
  have b2 : 1/(12*(1-A u 0)) ≤ 1/4 := (div_le_iff₀ upos).mpr (by linarith)
  rw [five_union_volume A ha l u lo up, five_multipliers.1, five_multipliers.2.1]
  refine ⟨by linarith, ?_, ?_⟩
  · intro h
    have el : A l 0 = 1/4 := by
      have := (div_eq_iff lp.ne').mp (show 1/(12*A l 0) = 1/3 by linarith)
      linarith
    have eu : A u 0 = 2/3 := by
      have := (div_eq_iff upos.ne').mp (show 1/(12*(1-A u 0)) = 1/4 by linarith)
      linarith
    exact ⟨⟨l,(five_row_complete (ha l)).2.2.trans (congrArg fiveRow el)⟩,
      ⟨u,(five_row_complete (ha u)).2.2.trans (congrArg fiveRow eu)⟩⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have el : A l 0 = 1/4 := le_antisymm (by have := lo i; rw [hi] at this; exact this) h1
    have eu : A u 0 = 2/3 := h2.antisymm (by have := up j; rw [hj] at this; exact this)
    rw [el,eu]; norm_num


/-- Exact optimum, with an explicit witness for each k≥2. -/
theorem five_optimum (k : ℕ) (hk : 2 ≤ k) :
    IsGreatest (unionScore '' {A : Fin k → Fin 4 → ℝ |
      ∀ i, A i ∈ groupCuts (4 : ZMod (4+1))}) (7/12) := by
  let _ : NeZero k := ⟨by omega⟩
  let A : Fin k → Fin 4 → ℝ := fun i => if i.val = 0 then fiveRow (1/4) else fiveRow (2/3)
  have ha (i) : A i ∈ groupCuts (4 : ZMod (4+1)) := by
    unfold A
    split <;> apply five_row_feasible <;> norm_num
  refine ⟨⟨A,ha,(five_optimal_iff A ha).2.mpr ?_⟩,?_⟩
  · rw [five_multipliers.1, five_multipliers.2.1]
    exact ⟨⟨⟨0,by omega⟩,rfl⟩,⟨⟨1,by omega⟩,rfl⟩⟩
  · rintro _ ⟨B,hB,rfl⟩
    exact (five_optimal_iff B hB).1

/-- The first nontrivial normalized instance of the unique pair theorem. -/
theorem five_unique_pair (A : Fin 2 → Fin 4 → ℝ)
    (ha : ∀ i, A i ∈ groupCuts (4 : ZMod (4+1))) :
    unionScore A = 7/12 ↔
      (A 0 = multiplierCut 4 0 ∧ A 1 = multiplierCut 3 1) ∨
      (A 1 = multiplierCut 4 0 ∧ A 0 = multiplierCut 3 1) := by
  rw [(five_optimal_iff A ha).2]
  have hne : multiplierCut 4 0 ≠ multiplierCut 3 1 := by
    rw [five_multipliers.1, five_multipliers.2.1]
    intro h
    have : (1:ℝ)/4 = 2/3 := congrFun h 0
    norm_num at this
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    fin_cases i <;> fin_cases j
    · exact (hne (hi.symm.trans hj)).elim
    · exact Or.inl ⟨hi,hj⟩
    · exact Or.inr ⟨hi,hj⟩
    · exact (hne (hi.symm.trans hj)).elim
  · rintro (⟨h,g⟩|⟨h,g⟩)
    · exact ⟨⟨0,h⟩,⟨1,g⟩⟩
    · exact ⟨⟨1,h⟩,⟨0,g⟩⟩

end
end JointCuts
