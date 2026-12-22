import Solver
open Finset
namespace Grid
inductive Calc (B : ℕ) where
  | lit (x : ℕ) (hx : x ≤ B)
  | plus (x y : Calc B)
  | neg (x : Calc B)
  | times (x y : Calc B)
  | over (x : Calc B) (d : ℕ) (hd : 0 < d) (hb : d ≤ B)
  | down (x : Calc B)
variable {B : ℕ}

def runQ : Calc B → ℤ × ℕ
  | .lit x _ => (x,1)
  | .plus x y => let a := runQ x; let b := runQ y
                 (a.1*b.2 + b.1*a.2,a.2*b.2)
  | .neg x => (-(runQ x).1,(runQ x).2)
  | .times x y => ((runQ x).1*(runQ y).1,(runQ x).2*(runQ y).2)
  | .over x d _ _ => ((runQ x).1,(runQ x).2*d)
  | .down x => ((runQ x).1 / (runQ x).2,1)

def nodes : Calc B → ℕ
  | .lit _ _ => 1
  | .plus x y | .times x y => nodes x + nodes y + 1
  | .neg x | .over x _ _ _ | .down x => nodes x + 1

noncomputable def meaning : Calc B → ℝ
  | .lit x _ => x
  | .plus x y => meaning x + meaning y
  | .neg x => -meaning x
  | .times x y => meaning x * meaning y
  | .over x d _ _ => meaning x / d
  | .down x => ⌊meaning x⌋

theorem runQ_correct (e : Calc B) :
    0 < (runQ e).2 ∧ meaning e = ((runQ e).1:ℝ)/(runQ e).2 := by
  induction e with
  | lit x h => simp [runQ,meaning]
  | neg x ih => simp [runQ,meaning,ih,neg_div]
  | times x y ix iy =>
    simp only [runQ,meaning,ix.2,iy.2,Nat.cast_mul,Int.cast_mul,div_mul_div_comm]
    exact ⟨Nat.mul_pos ix.1 iy.1,trivial⟩
  | plus x y ix iy =>
    have hx : (0:ℝ) < (runQ x).2 := by exact_mod_cast ix.1
    have hy : (0:ℝ) < (runQ y).2 := by exact_mod_cast iy.1
    simp only [runQ,meaning,ix.2,iy.2,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    refine ⟨Nat.mul_pos ix.1 iy.1,?_⟩
    field_simp
  | over x d h _ ih =>
    simp only [runQ,meaning,ih.2,div_div,Nat.cast_mul]
    exact ⟨Nat.mul_pos ih.1 h,trivial⟩
  | down x ih => simp [runQ,meaning,ih.2,Int.floor_div_natCast]

theorem runQ_size (hb : 2 ≤ B) (e : Calc B) :
    (runQ e).1.natAbs ≤ B^nodes e ∧ (runQ e).2 ≤ B^nodes e := by
  have h1 : 1 ≤ B := by omega
  have grow (n : ℕ) : B^n ≤ B^(n+1) := Nat.pow_le_pow_right h1 (by omega)
  induction e with
  | lit x h => simpa [runQ,nodes] using And.intro h h1
  | neg x ih =>
    simp only [runQ,nodes,Int.natAbs_neg]
    exact ⟨ih.1.trans (grow _),ih.2.trans (grow _)⟩
  | down x ih =>
    simp only [runQ,nodes]
    exact ⟨(Int.natAbs_ediv_le_natAbs _ _).trans (ih.1.trans (grow _)),one_le_pow₀ h1⟩
  | over x d h hd ih =>
    simp only [runQ,nodes]
    exact ⟨ih.1.trans (grow _),by rw [pow_succ]; exact Nat.mul_le_mul ih.2 hd⟩
  | times x y ix iy =>
    simp only [runQ,nodes,Int.natAbs_mul]
    constructor
    · apply le_trans _ (grow _); rw [pow_add]; exact Nat.mul_le_mul ix.1 iy.1
    · apply le_trans _ (grow _); rw [pow_add]; exact Nat.mul_le_mul ix.2 iy.2
  | plus x y ix iy =>
    simp only [runQ,nodes]
    constructor
    · apply (Int.natAbs_add_le _ _).trans
      simp only [Int.natAbs_mul,Int.natAbs_natCast]
      rw [pow_succ,pow_add]
      apply le_trans _ (Nat.mul_le_mul_left _ hb)
      rw [mul_two]
      exact Nat.add_le_add (Nat.mul_le_mul ix.1 iy.2)
        (by rw [Nat.mul_comm (runQ y).1.natAbs]; exact Nat.mul_le_mul ix.2 iy.1)
    · apply le_trans _ (grow _); rw [pow_add]; exact Nat.mul_le_mul ix.2 iy.2
end Grid
