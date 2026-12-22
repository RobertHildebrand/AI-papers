import ENormal
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 2200000
variable {I : Type} [Fintype I] [DecidableEq I]

def lossAll (m F : ℕ) := max (broadLoss m F) ((8:ℝ)^(m+1))

theorem all_bounds (b W : I → ℕ) (N F M : ℕ) (hn : 0 < N) (hf : 0 < F) (hm : 0 < M)
    (hb : ∀ i, 0 < b i) (hw : ∀ i, b i ≤ W i ∧ W i ≤ N)
    (U : Set (Option I → ℝ)) (hne : (intrinsicInterior ℝ U).Nonempty) (inner : broad U W N F) (outerH : narrow U b W N M)
    {A : ℝ} (ha : Andrews (Fintype.card I + 1) A) :
    let l := fun i => padlen (W i) (b i)
    let R := cap U (rect (sides b N))
    ∃ s, (∀ t, price b l N s ≤ price b l N t) ∧
      price b l N s ≤ lossAll (Fintype.card I) F * R ∧
      (R:ℝ) ≤ A * (dilation (Option I) M:ℝ)^(Fintype.card I + 1) *
        price b l N s * (tagCount (Option I):ℝ) := by
  intro l R
  have np : 0 < N := by omega
  have hL (i) : 0 < l i := (pad_facts (H:=W i) (hb i)).1
  have hq (i) : 0 < effective b l i := Nat.mul_pos (hb i) (hL i)
  obtain ⟨s,ht,mx⟩ := choose_cut _ _ hq np
  have vol : 0 < volume b N := mul_pos (by positivity) (prod_pos fun i _ => by exact_mod_cast hb i)
  have lo : price b l N s ≤ lossAll (Fintype.card I) F * R := by
    by_cases h8 : 8 ≤ N
    · exact (broad_lower b W N F h8 hf hb hw U inner s ht mx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h1 : 1 ≤ scale (effective b l) N s ^ 2 := by
      have e := scale_pow (effective b l) N ∅
      simp only [prod_empty,mul_one,card_empty,zero_add] at e
      have p : 0 ≤ scale (effective b l) N ∅ := by unfold scale;positivity
      exact (show (1:ℝ) ≤ N by exact_mod_cast hn).trans (e.ge.trans (pow_le_pow_left₀ p (mx ∅) 2))
    have ub : volume b N ≤ 8^(Fintype.card I + 1) := by
      rw [pow_succ',volume]
      have hN : (N:ℝ) ≤ 8 := by exact_mod_cast (show N ≤ 8 by omega)
      apply mul_le_mul hN _ (by positivity) (by norm_num)
      simpa using (prod_le_prod (s:=univ) (f:=fun i => (b i:ℝ)) (g:=fun _ => (8:ℝ))
        (fun _ _ => by positivity) (fun i _ => (Nat.cast_le.mpr ((hw i).1.trans (hw i).2)).trans hN))
    have hside (i) : 0 < sides b N i := by cases i with
      | none => exact hn
      | some i => exact hb i
    have hp : 1 ≤ R := cap_pos hne ⟨_,(mem_rect _).mpr ⟨fun _ => 0,hside,rfl⟩⟩
    have ll : 8^(Fintype.card I + 1) ≤ lossAll (Fintype.card I) F := le_max_right _ _
    exact (div_le_self vol.le h1).trans (ub.trans (ll.trans
      (le_mul_of_one_le_right (by exact le_trans (by positivity) ll) (by exact_mod_cast hp))))
  refine ⟨s,?_,lo,?_⟩
  · intro t
    have hi : 0 < ∏ i ∈ t, (effective b l i:ℝ) :=
      prod_pos (fun i _ => by exact_mod_cast hq i)
    have hp : 0 < scale (effective b l) N t := Real.rpow_pos_of_pos (mul_pos (by positivity) hi) _
    exact div_le_div_of_nonneg_left vol.le (pow_pos hp 2) (pow_le_pow_left₀ hp.le (mx t) 2)
  have pos : 0 < R := by
    by_contra! he
    have hz : R = 0 := Nat.eq_zero_of_le_zero he
    rw [hz,Nat.cast_zero,mul_zero] at lo
    exact (div_pos vol (pow_pos ht 2)).not_ge lo
  have dom (t) (hu : t ∈ intrinsicInterior ℝ U) : ∃ d, dominates (sides b N) (sides l 1) M t d := by
    have step (i : Option I) : ∃ j, sides l 1 j = 1 ∧ (1 < sides l 1 i →
        sides b N i*sides l 1 i^2 ≤ sides b N j ∧ 0 < (M:ℝ)* |t j| ∧ |t i| ≤ (M:ℝ)* |t j|) := by
      by_cases hi : 1 < sides l 1 i
      case neg => exact ⟨none,rfl,fun h => (hi h).elim⟩
      cases i with
      | none => simp [sides] at hi
      | some i =>
        change 1 < padlen (W i) (b i) at hi
        have lt : b i < W i := by
          apply lt_of_le_of_ne (hw i).1
          intro e
          rw [← e,pad_one (hb i)] at hi
          omega
        obtain ⟨j,hj,ej,pj,bj⟩ := outerH t hu i lt
        refine ⟨j,?_,fun _ => ⟨((pad_facts (hb i)).2.1 hi).trans hj,
          mul_pos (by positivity) pj,bj⟩⟩
        cases j with
        | none => rfl
        | some j =>
          change b j = W j at ej
          change padlen (W j) (b j) = 1
          rw [← ej,pad_one (hb j)]
    choose d hd hh using step
    exact ⟨d,hd,hh⟩
  obtain ⟨d,Y,sub,v,h1,h2,sz⟩ := largest_class _ _ _ _ dom pos
  have ub := many_upper d M b l N hb np hL h1 h2 Y sub v ha s
  have sz' : (R:ℝ) ≤ Y.card*(tagCount (Option I):ℝ) := by unfold R tagCount;exact_mod_cast sz
  exact sz'.trans (mul_le_mul_of_nonneg_right ub (by positivity))
end Sector
