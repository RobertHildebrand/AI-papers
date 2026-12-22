import Upper
import Positive
open Finset
noncomputable section
namespace Grid

def Block (K m : ℕ) (l : List ℕ) :=
  l.sum = m ∧ (m > 0 → 1 ∈ l) ∧ (∀ w ∈ l, 0 < w) ∧ Full K l ∧
    l.length = if m = 0 then 0 else Nat.log (K+1) (K*m) + 1

theorem make_block {K : ℕ} (hK : K > 0) (m : ℕ) : ∃ l, Block K m l := by
  by_cases h : m = 0
  · subst m
    refine ⟨[],by simp,by simp,by simp,?_,by simp⟩
    intro y hy
    simp at hy
    subst y; exact Digit.zero
  have h1 : K*m ≠ 0 := by positivity
  have lo := Nat.pow_log_le_self (K+1) h1
  have hi := Nat.lt_pow_succ_log_self (show 1 < K+1 by omega) (K*m)
  obtain ⟨l,hl,hs,ho,hp,hf⟩ := block (Nat.lt_succ_of_le lo) hi
  exact ⟨l,hs,fun _ => ho,hp,hf,by rw [if_neg h,hl]⟩

variable {I : Type} [Fintype I] [DecidableEq I]
def coords {q : I → ℕ} {H : ℕ} (x : Point q H) : Option I → ℕ
  | none => x.2.val
  | some i => (x.1 i).val

/-- Finite LP lower bound. The largest side is the height. The offset
can be any coordinate. Each attainable objective tuple has a Digit proof. -/
theorem lift (K : ℕ) (hK : 0 < K) (m : Option I → ℕ)
    (off : Option I) (H : ℕ) (q : I → ℕ)
    (hh : H = K*m none + 1) (hside : ∀ i, q i = K*m (some i) + 1)
    (hH : 1 ≤ H) (hmax : ∀ i, q i ≤ H) :
    ∃ (s : Finset I) (A : Finset (Point q H)) (G : Finset ↥A)
      (l : Option I → List ℕ) (v : ↥A → Option I → ℕ),
      (∀ t, cost q H s ≤ cost q H t) ∧
      cost q H s ≤ 4 * (8*((Fintype.card I:ℝ)+1))^(Fintype.card I+1) *
        3^Fintype.card I * 2^(Fintype.card I+1) * G.card ∧
      (∀ i, Block K (m i) (l i)) ∧ (∀ x i, Digit K (l i) (v x i)) ∧
      ∀ x ∈ G, ∃ t : Option I → ℝ, t off = 1 ∧ (∀ i, 0 < t i) ∧
        ∀ y, x ≠ y → value t (v y) < value t (v x) := by
  classical
  obtain ⟨s,A,hmin,hsep,hc,_⟩ := extremal (q:=q) hH (fun i => by rw [hside]; omega) hmax
  let u := fun x : ↥A => coords x.val
  let B := fun j => K*m j
  have hu (x : ↥A) (i : Option I) : u x i ≤ B i := by
    cases i with
    | none =>
      have h := x.val.2.isLt
      exact Nat.le_of_lt_succ (h.trans_le hh.le)
    | some i =>
      have h := (x.val.1 i).isLt
      exact Nat.le_of_lt_succ (h.trans_le (hside i).le)
  have sep (x : ↥A) : ∃ a, ∀ y, x ≠ y → value a (u y) < value a (u x) := by
    obtain ⟨a,b,he⟩ := hsep x.val x.property
    let c : Option I → ℝ := fun j => Option.elim j b a
    have heq (y : ↥A) : value c (u y) = lin a b y.val := by
      unfold value; rw [Fintype.sum_option]; rfl
    refine ⟨c,fun y h => ?_⟩
    rw [heq,heq]
    exact he y.val y.property (fun e => h (Subtype.ext e))
  obtain ⟨c,G,hg,hb,ht⟩ := positive u B hu off sep
  choose l hl using fun i => make_block hK (m i)
  refine ⟨s,A,G,l,fun x => reflectBox B c (u x),hmin,?_,hl,?_,ht⟩
  · rw [Fintype.card_coe,Fintype.card_option] at hg
    have hh' : (A.card:ℝ) ≤ 2^(Fintype.card I+1) * (G.card:ℝ) := by exact_mod_cast hg
    rw [mul_assoc _ ((2:ℝ)^(Fintype.card I+1))]
    exact hc.trans (mul_le_mul_of_nonneg_left hh' (by positivity))
  · intro x i
    apply (hl i).2.2.2.1
    rw [(hl i).1]
    exact hb x i
end Grid
