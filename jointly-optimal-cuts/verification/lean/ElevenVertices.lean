import ElevenFaces
import Saturation
open Set
namespace JointCuts
set_option maxHeartbeats 8000000

/-- A unique minimizer of a linear form in the four free coordinates. -/
theorem exposed11 {a b c d : ℝ} (hv : row11 a b c d ∈ groupCuts (10 : ZMod (10+1)))
    (p q r s : ℝ) (h : ∀ x y z w : ℝ, (∀ i, 0 ≤ slack11 x y z w i) →
      p*x+q*y+r*z+s*w ≤ p*a+q*b+r*c+s*d → x=a ∧ y=b ∧ z=c ∧ w=d) :
    row11 a b c d ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1))) := by
  let f := fun v : Fin 10 → ℝ => p*v 0+q*v 1+r*v 2+s*v 3
  have unique (v) (e : v ∈ groupCuts (10 : ZMod (10+1)))
      (le : f v ≤ f (row11 a b c d)) : v = row11 a b c d := by
    obtain ⟨x,y,z,w,rfl,hx⟩ := reduce11 e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h x y z w hx le
    rfl
  refine ⟨hv,?_⟩
  rintro u hu v hv' ⟨t,k,ht,hk,hs,he⟩
  have lower : f (row11 a b c d) ≤ f v := by
    by_contra! lt
    exact lt.ne (congrArg f (unique v hv' lt.le))
  have eq : t*f u+k*f v=f (row11 a b c d) := by
    rw [← he]
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply unique u hu
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_left lower hk.le,
    congrArg (fun l : ℝ => l * f (row11 a b c d)) hs]

/-- Sum the active facet normals at each listed row. -/
theorem extreme11 (i : Fin 18) : cuts11 i ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1))) := by
  fin_cases i
  · change cuts11 0 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_0.1]
    apply exposed11 (feasible11 cuts11_data_0.2) (4) (3) (2) (1)
    intro x y z w h he
    have h0 : 0 ≤ x + x - y := h 0
    have h1 : 0 ≤ x + y - z := h 1
    have h2 : 0 ≤ x + z - w := h 2
    have h3 : 0 ≤ y + y - w := h 3
    have h4 : 0 ≤ y + w - (1-w) := h 4
    have h5 : 0 ≤ z + z - (1-w) := h 5
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 1 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_1.1]
    apply exposed11 (feasible11 cuts11_data_1.2) (3) (1) (-4) (2)
    intro x y z w h he
    have h0 : 0 ≤ x + x - y := h 0
    have h1 : 0 ≤ x + y - z := h 1
    have h4 : 0 ≤ y + w - (1-w) := h 4
    have h11 : 0 ≤ (1-z) + (1-z) - z := h 11
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 2 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_2.1]
    apply exposed11 (feasible11 cuts11_data_2.2) (3) (1) (-4) (-5)
    intro x y z w h he
    have h0 : 0 ≤ x + x - y := h 0
    have h1 : 0 ≤ x + y - z := h 1
    have h2 : 0 ≤ x + z - w := h 2
    have h3 : 0 ≤ y + y - w := h 3
    have h9 : 0 ≤ (1-w) + (1-w) - x := h 9
    have h10 : 0 ≤ (1-w) + (1-z) - y := h 10
    have h11 : 0 ≤ (1-z) + (1-z) - z := h 11
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 3 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_3.1]
    apply exposed11 (feasible11 cuts11_data_3.2) (3) (-3) (3) (0)
    intro x y z w h he
    have h0 : 0 ≤ x + x - y := h 0
    have h2 : 0 ≤ x + z - w := h 2
    have h5 : 0 ≤ z + z - (1-w) := h 5
    have h8 : 0 ≤ (1/2) + (1-y) - y := h 8
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 4 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_4.1]
    apply exposed11 (feasible11 cuts11_data_4.2) (1) (-3) (2) (4)
    intro x y z w h he
    have h0 : 0 ≤ x + x - y := h 0
    have h4 : 0 ≤ y + w - (1-w) := h 4
    have h5 : 0 ≤ z + z - (1-w) := h 5
    have h7 : 0 ≤ w + (1-y) - x := h 7
    have h8 : 0 ≤ (1/2) + (1-y) - y := h 8
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 5 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_5.1]
    apply exposed11 (feasible11 cuts11_data_5.2) (2) (-4) (0) (-4)
    intro x y z w h he
    have h0 : 0 ≤ x + x - y := h 0
    have h2 : 0 ≤ x + z - w := h 2
    have h8 : 0 ≤ (1/2) + (1-y) - y := h 8
    have h9 : 0 ≤ (1-w) + (1-w) - x := h 9
    have h10 : 0 ≤ (1-w) + (1-z) - y := h 10
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 6 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_6.1]
    apply exposed11 (feasible11 cuts11_data_6.2) (1) (-3) (-3) (3)
    intro x y z w h he
    have h0 : 0 ≤ x + x - y := h 0
    have h4 : 0 ≤ y + w - (1-w) := h 4
    have h7 : 0 ≤ w + (1-y) - x := h 7
    have h8 : 0 ≤ (1/2) + (1-y) - y := h 8
    have h11 : 0 ≤ (1-z) + (1-z) - z := h 11
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 7 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_7.1]
    apply exposed11 (feasible11 cuts11_data_7.2) (2) (-4) (-4) (-1)
    intro x y z w h he
    have h0 : 0 ≤ x + x - y := h 0
    have h8 : 0 ≤ (1/2) + (1-y) - y := h 8
    have h10 : 0 ≤ (1-w) + (1-z) - y := h 10
    have h11 : 0 ≤ (1-z) + (1-z) - z := h 11
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 8 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_8.1]
    apply exposed11 (feasible11 cuts11_data_8.2) (1) (4) (-4) (1)
    intro x y z w h he
    have h1 : 0 ≤ x + y - z := h 1
    have h3 : 0 ≤ y + y - w := h 3
    have h4 : 0 ≤ y + w - (1-w) := h 4
    have h11 : 0 ≤ (1-z) + (1-z) - z := h 11
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 9 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_9.1]
    apply exposed11 (feasible11 cuts11_data_9.2) (-2) (2) (4) (-3)
    intro x y z w h he
    have h2 : 0 ≤ x + z - w := h 2
    have h3 : 0 ≤ y + y - w := h 3
    have h5 : 0 ≤ z + z - (1-w) := h 5
    have h6 : 0 ≤ z + (1-x) - x := h 6
    have h9 : 0 ≤ (1-w) + (1-w) - x := h 9
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 10 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_10.1]
    apply exposed11 (feasible11 cuts11_data_10.2) (-2) (-2) (4) (-2)
    intro x y z w h he
    have h2 : 0 ≤ x + z - w := h 2
    have h5 : 0 ≤ z + z - (1-w) := h 5
    have h6 : 0 ≤ z + (1-x) - x := h 6
    have h8 : 0 ≤ (1/2) + (1-y) - y := h 8
    have h9 : 0 ≤ (1-w) + (1-w) - x := h 9
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 11 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_11.1]
    apply exposed11 (feasible11 cuts11_data_11.2) (-2) (3) (3) (2)
    intro x y z w h he
    have h3 : 0 ≤ y + y - w := h 3
    have h4 : 0 ≤ y + w - (1-w) := h 4
    have h5 : 0 ≤ z + z - (1-w) := h 5
    have h6 : 0 ≤ z + (1-x) - x := h 6
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 12 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_12.1]
    apply exposed11 (feasible11 cuts11_data_12.2) (-3) (-3) (3) (2)
    intro x y z w h he
    have h5 : 0 ≤ z + z - (1-w) := h 5
    have h6 : 0 ≤ z + (1-x) - x := h 6
    have h7 : 0 ≤ w + (1-y) - x := h 7
    have h8 : 0 ≤ (1/2) + (1-y) - y := h 8
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 13 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_13.1]
    apply exposed11 (feasible11 cuts11_data_13.2) (-3) (0) (3) (4)
    intro x y z w h he
    have h4 : 0 ≤ y + w - (1-w) := h 4
    have h5 : 0 ≤ z + z - (1-w) := h 5
    have h6 : 0 ≤ z + (1-x) - x := h 6
    have h7 : 0 ≤ w + (1-y) - x := h 7
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 14 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_14.1]
    apply exposed11 (feasible11 cuts11_data_14.2) (-2) (3) (-2) (1)
    intro x y z w h he
    have h3 : 0 ≤ y + y - w := h 3
    have h4 : 0 ≤ y + w - (1-w) := h 4
    have h6 : 0 ≤ z + (1-x) - x := h 6
    have h11 : 0 ≤ (1-z) + (1-z) - z := h 11
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 15 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_15.1]
    apply exposed11 (feasible11 cuts11_data_15.2) (-3) (2) (-2) (-3)
    intro x y z w h he
    have h3 : 0 ≤ y + y - w := h 3
    have h6 : 0 ≤ z + (1-x) - x := h 6
    have h9 : 0 ≤ (1-w) + (1-w) - x := h 9
    have h11 : 0 ≤ (1-z) + (1-z) - z := h 11
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 16 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_16.1]
    apply exposed11 (feasible11 cuts11_data_16.2) (-3) (0) (-2) (3)
    intro x y z w h he
    have h4 : 0 ≤ y + w - (1-w) := h 4
    have h6 : 0 ≤ z + (1-x) - x := h 6
    have h7 : 0 ≤ w + (1-y) - x := h 7
    have h11 : 0 ≤ (1-z) + (1-z) - z := h 11
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · change cuts11 17 ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1)))
    rw [cuts11_data_17.1]
    apply exposed11 (feasible11 cuts11_data_17.2) (-4) (-4) (-3) (-2)
    intro x y z w h he
    have h6 : 0 ≤ z + (1-x) - x := h 6
    have h7 : 0 ≤ w + (1-y) - x := h 7
    have h8 : 0 ≤ (1/2) + (1-y) - y := h 8
    have h9 : 0 ≤ (1-w) + (1-w) - x := h 9
    have h10 : 0 ≤ (1-w) + (1-z) - y := h 10
    have h11 : 0 ≤ (1-z) + (1-z) - z := h 11
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem eleven_vertex_set :
    extremePoints ℝ (groupCuts (10 : ZMod (10+1))) = range cuts11 := by
  refine extreme11_subset.antisymm ?_
  rintro _ ⟨i,rfl⟩
  exact extreme11 i

theorem eleven_saturation {k : ℕ} (A : Fin k → Fin 10 → ℝ)
    (ha : ∀ i, A i ∈ groupCuts (10 : ZMod (10+1))) :
    unionScore A ≤ unionScore cuts11 ∧
    (unionScore A = unionScore cuts11 ↔ range cuts11 ⊆ range A) := by
  let _ : Fact (10+1).Prime := ⟨by decide⟩
  have h := saturated_optimum (b := (10 : ZMod (10+1))) (by decide) cuts11
    cuts11_feasible eleven_vertex_set.le A ha
  rwa [eleven_vertex_set] at h


theorem cuts11_injective : Function.Injective cuts11 := by
  have test : ∀ i j : Fin 18, rows11 i 0 = rows11 j 0 → rows11 i 1 = rows11 j 1 →
      rows11 i 2 = rows11 j 2 → rows11 i 3 = rows11 j 3 → i = j := by decide +kernel
  intro i j h
  have eq (t : Fin 10) : rows11 i t = rows11 j t := by
    have he : (rows11 i t : ℝ) = (rows11 j t : ℝ) := congrFun h t
    exact_mod_cast he
  exact test i j (eq 0) (eq 1) (eq 2) (eq 3)

theorem eleven_unique_full (A : Fin 18 → Fin 10 → ℝ)
    (ha : ∀ i, A i ∈ groupCuts (10 : ZMod (10+1))) :
    unionScore A = unionScore cuts11 ↔
      ∃ σ : Equiv.Perm (Fin 18), A = cuts11 ∘ σ := by
  constructor
  · intro he
    have h := (eleven_saturation A ha).2.mp he
    choose f hf using (fun i => show ∃ j, A j = cuts11 i from h (mem_range_self i))
    have fi : Function.Injective f := fun i j hij =>
      cuts11_injective ((hf i).symm.trans ((congrArg A hij).trans (hf j)))
    let e := Equiv.ofBijective f ⟨fi, Finite.surjective_of_injective fi⟩
    refine ⟨e.symm, ?_⟩
    funext i
    exact (congrArg A (e.apply_symm_apply i)).symm.trans (hf (e.symm i))
  · rintro ⟨σ,rfl⟩
    exact unionScore_perm _ _

end JointCuts
