import ScanBits
open Finset
namespace Grid
variable {B b n : ℕ}

def charge (w : ℕ) : Calc B → ℕ
  | .lit _ _ => w^2
  | .plus x y => charge w x + charge w y + 4*w^2
  | .times x y => charge w x + charge w y + 2*w^2
  | .neg x | .down x | .over x _ _ _ => charge w x + w^2

theorem circuit_charge (w : ℕ) (e : Calc B) : charge w e ≤ nodes e * (4*w^2) := by
  induction e <;> simp only [charge,nodes,add_mul,one_mul] <;> omega

def Safe (w : ℕ) (e : Calc B) : Prop :=
  (runQ e).1.natAbs < 2^w ∧ (runQ e).2 < 2^w ∧
  match e with
  | .lit _ _ => True
  | .plus x y | .times x y => Safe w x ∧ Safe w y
  | .neg x | .down x | .over x _ _ _ => Safe w x

theorem safe_nodes (hb : 2 ≤ B) (hw : B ≤ 2^b) (e : Calc B) (hn : nodes e ≤ n) :
    Safe (b*n+1) e := by
  have aux (x : Calc B) (h : nodes x ≤ n) :
      (runQ x).1.natAbs < 2^(b*n+1) ∧ (runQ x).2 < 2^(b*n+1) := by
    have lt : B^nodes x < 2^(b*n+1) := by
      apply lt_of_le_of_lt (Nat.pow_le_pow_left hw _)
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_of_le (Nat.mul_le_mul_left b h))
    exact ⟨lt_of_le_of_lt (runQ_size hb x).1 lt,lt_of_le_of_lt (runQ_size hb x).2 lt⟩
  induction e <;> simp only [Safe] <;>
    refine ⟨(aux _ hn).1,(aux _ hn).2,?_⟩ <;>
    simp only [nodes] at hn <;> first | trivial | (apply_assumption <;> omega) | (constructor <;> apply_assumption <;> omega)

theorem costed_value {x : ℝ} (hb : 2 ≤ B) (hw : B ≤ 2^b) (h : Built B n x) :
    ∃ e : Calc B, meaning e = x ∧ Safe (b*n+1) e ∧
      charge (2*(b*n+1)+1) e ≤ n*(4*(2*(b*n+1)+1)^2) := by
  obtain ⟨e,he,rfl⟩ := h
  exact ⟨e,rfl,safe_nodes hb hw e he,(circuit_charge _ e).trans (Nat.mul_le_mul_right _ he)⟩

def price (m b : ℕ) :=
  let N := 16+33*m
  (12*N+10)*(2*(b*N+1)+1)^2

theorem total_charge {I : Type} [Fintype I] [DecidableEq I] (q a : I → ℕ)
    (hq : ∀ i, 0 < q i) (ha : ∀ i, a i ≤ q i)
    {H p : ℕ} [Fact p.Prime] (hh : 1 ≤ H)
    (hp : p ≤ 2*(searchCap (Fintype.card I)*H)) (bits : ℕ) :
    let m := Fintype.card I
    let d := m+1
    let R := 2*searchCap m
    let V := H * ∏ i, q i
    ((R*H)^2+scans p a)*price m bits ≤
       (R^2+R^d)*V^max d 2*price m bits :=
  Nat.mul_le_mul_right _ (search_work q a hq ha hh hp)
end Grid
