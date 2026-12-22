import DUpper
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

def effective (b l : I → ℕ) (i : I) := b i * l i
def price (b l : I → ℕ) (N : ℕ) (s : Finset I) :=
  volume b N / (scale (effective b l) N s)^2

theorem thick_upper (j : I) (b l : I → ℕ) (N : ℕ) (hb : ∀ i, 0 < b i)
    (hn : 0 < N) (hc : copies (sides b N) (sides l 1) (some j))
    {A : ℝ} (ha : Andrews (Fintype.card I + 1) A) (s : Finset I) :
    (cap (cube (some j)) (rect (sides b N)):ℝ) ≤
      A * (factor (Option I):ℝ)^(Fintype.card I + 1) * price b l N s := by
  let f := factor (Option I)
  let Q := effective b l
  let B := fun i => f*Q i
  have hf : 1 ≤ f := by unfold f factor;omega
  have hfr : (1:ℝ) ≤ f := by exact_mod_cast hf
  have hc' := replicate (sides b N) (sides l 1) (some j) hc
  have eq : (fun i => factor (Option I) * (sides b N i * sides l 1 i)) = sides B (f*N) := by
    funext i; cases i <;> simp [sides,B,Q,effective,f]
  rw [eq,Fintype.prod_option] at hc'
  simp only [sides,one_mul] at hc'
  obtain ⟨X,hX,hv,he⟩ := (vertex_max (rect (sides B (f*N)))).1
  have hi := outer_bound ha X hX s
  have hh := hc'.trans (he.ge.trans (card_le_card hv))
  have hh' := (Nat.cast_le (α:=ℝ)).mpr hh
  rw [Nat.cast_mul,Nat.cast_prod] at hh'
  let L : ℝ := ∏ i, (l i:ℝ)
  have hl (i : I) : 0 < (l i:ℝ) := by exact_mod_cast (show 0 < l i from hc.2.1 (some i))
  have hL : 0 < L := prod_pos (fun i _ => hl i)
  have hQ (i : I) : 0 < (Q i:ℝ) := by
    have := hb i
    have := hl i
    unfold Q effective;push_cast; positivity
  have hs : scale Q N s ≤ scale B (f*N) s := by
    have pf : 0 < (f:ℝ) := by linarith
    unfold scale
    apply Real.rpow_le_rpow _ _ (by positivity)
    · exact mul_nonneg (by positivity) (prod_nonneg fun i _ => (hQ i).le)
    · rw [Nat.cast_mul]
      apply mul_le_mul (by nlinarith [Nat.cast_nonneg (α:=ℝ) N]) _
        (prod_nonneg fun i _ => (hQ i).le) (by positivity)
      apply prod_le_prod (fun i _ => (hQ i).le)
      intro i _
      unfold B
      rw [Nat.cast_mul]
      nlinarith [hQ i]
  have hv' : volume B (f*N) = (f:ℝ)^(Fintype.card I+1) * volume b N * L := by
    simp only [volume,B,Q,effective,L,Nat.cast_mul,prod_mul_distrib,prod_const,card_univ,pow_succ]
    ring
  apply le_of_mul_le_mul_right _ hL
  apply (hh'.trans hi).trans
  unfold cost
  have hp : 0 < scale Q N s := Real.rpow_pos_of_pos (mul_pos (by positivity)
    (prod_pos fun i _ => hQ i)) _
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by unfold volume;exact mul_nonneg (by positivity) (prod_nonneg fun i _ => by positivity) :
      0 ≤ volume B (f*N)) (pow_pos hp 2) (pow_le_pow_left₀ hp.le hs 2)) ha.1)
  rw [hv']
  change _ ≤ A * (f:ℝ)^(Fintype.card I+1) * (volume b N / (scale Q N s)^2) * L
  exact le_of_eq (by ring)
end Sector
