import DSlope
import DBase
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

theorem form_graph (j : I) (N : ℕ) (b Q : I → ℕ) (hb : ∀ i, 0 < b i)
    (le : ∀ i, b i ≤ N) (hl : ∀ i, b i ≤ Q i)
    (sq : ∀ i, b j * b i ≤ 4*(Q i)^2)
    (C : ℝ) (hc : C = 8*((Fintype.card I:ℝ)+1))
    {n : I → ℕ} (z : Pts n → ℤ) (G : Finset (Pts n)) (a w : I → ℝ)
    (hn : ∀ i, n i ≤ b i) (hz : ∀ x, (N:ℝ)/4 ≤ z x ∧ z x < N)
    (ha : ∀ i, 0 ≤ a i ∧ a i < 1) (hw : ∀ i, w i = ((N:ℝ)/C)/(Q i:ℝ)^2)
    (hshort : ∀ x : Pts n, ∀ i, ((x i).val:ℝ) ≤ (b i:ℝ)/(16*C))
    (hs : ∀ x ∈ G, ∀ y, x ≠ y →
        score a w (fun i => (x i).val) (fun i => (y i).val) (z y) <
        score a w (fun i => (x i).val) (fun i => (x i).val) (z x)) :
    G.card ≤ cap (cube (some j)) (rect (sides b N)) := by
  obtain ⟨k,hk,hbud,he,hbig⟩ := tune j N b hb le
  let u := fun (x : Pts n) i => (x i).val
  let f := fun x => liftZ k (u x) (z x)
  have cp : 1 ≤ C := by rw [hc];linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  have hj : 0 < (b j:ℝ) := by exact_mod_cast hb j
  have hl' : (b j:ℝ) ≤ N := by exact_mod_cast le j
  have np := hj.trans_le hl'
  have ratio : 1 ≤ (N:ℝ)/b j := (le_div_iff₀ hj).mpr (by simpa using hl')
  apply score_count G f
  · intro x _
    let p := ∑ i, k i * u x i
    have h : (p:ℝ) ≤ (N:ℝ)/4 := by
      simpa only [p,Nat.cast_sum,Nat.cast_mul] using band N C hc b k hbud (u x) (hshort x)
    have hp : (p:ℤ) ≤ z x := by exact_mod_cast h.trans (hz x).1
    let v : Option I → ℕ := fun i => Option.elim i (z x - (p:ℤ)).toNat (u x)
    apply (mem_rect _).mpr
    refine ⟨v,?_,?_⟩
    · intro i
      cases i with
      | none =>
        change (z x - (p:ℤ)).toNat < N
        have := (hz x).2
        omega
      | some i => exact (x i).isLt.trans_le (hn i)
    · ext i
      cases i with
      | none =>
        change (((z x - (p:ℤ)).toNat:ℕ):ℝ) = (z x:ℝ)-∑ i, (k i:ℝ)*u x i
        rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hp)]
        simp [p]
      | some i => rfl
  intro x hx
  let r := coeff a w (fun i => (x i).val) k
  have cv (i : I) : 0 ≤ 2*w i*((x i).val:ℝ) ∧ 2*w i*((x i).val:ℝ) ≤ (N:ℝ)/b j := by
    rw [hw]
    have hbi : 0 < (b i:ℝ) := by exact_mod_cast hb i
    have hqi : 0 < (Q i:ℝ) := by exact_mod_cast (hb i).trans_le (hl i)
    have hc' : 0 < C := by linarith
    exact ⟨by positivity,small_curve _ _ _ _ _ _ np hj hbi hqi cp
      (by exact_mod_cast sq i) (hshort x i)⟩
  have hbj : 1+(N:ℝ)/b j < r (some j) := by
    change _ < (k j:ℝ)-a j+2*w j*(x j).val
    rw [mul_div_assoc] at hbig
    linarith [(ha j).2,(cv j).1]
  refine ⟨r,?_,?_,?_⟩
  · intro i
    cases i with
    | none => exact zero_lt_one
    | some i =>
      change 0 < (k i:ℝ)-a i+2*w i*(x i).val
      have hk' : (1:ℝ) ≤ k i := by exact_mod_cast hk i
      linarith [(ha i).2,(cv i).1]
  · intro i ne
    apply lt_of_le_of_lt _ hbj
    cases i with
    | none => change (1:ℝ) ≤ _;linarith
    | some i =>
      change (k i:ℝ)-a i+2*w i*(x i).val ≤ _
      rw [he i (fun e => ne (congrArg some e)),Nat.cast_one]
      linarith [(ha i).1,(cv i).2]
  intro y _ ne
  unfold f r
  rw [identity_score,identity_score]
  exact hs x hx y ne
end Sector
