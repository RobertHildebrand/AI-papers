import Grid
open Finset
namespace Grid
/-- An attainable sum of a list of weights with digits in 0,...,K. -/
inductive Digit (K : ℕ) : List ℕ → ℕ → Prop where
  | zero : Digit K [] 0
  | next {l : List ℕ} {y t : ℕ} (w : ℕ) (h : Digit K l y) (ht : t ≤ K) :
      Digit K (w :: l) (y + t*w)

def Full (K : ℕ) (l : List ℕ) := ∀ y, y ≤ K*l.sum → Digit K l y

theorem extend {K w : ℕ} {l : List ℕ} (h : Full K l)
    (hw : 0 < w) (hg : w ≤ K*l.sum+1) : Full K (w::l) := by
  intro y hy
  simp only [List.sum_cons,mul_add] at hy
  by_cases ht : y/w ≤ K
  · have hr : y%w ≤ K*l.sum := by have := Nat.mod_lt y hw; omega
    have he : y%w+y/w*w = y := by rw [mul_comm,add_comm]; exact Nat.div_add_mod y w
    exact he ▸ Digit.next w (h _ hr) ht
  · have hm : K*w ≤ y := le_trans
      (Nat.mul_le_mul_right w (le_of_not_ge ht)) (Nat.div_mul_le_self _ _)
    have hd := Digit.next w (h (y-K*w) (by omega)) (le_refl K)
    rwa [Nat.sub_add_cancel hm] at hd

def radix (K : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => (K+1)^n :: radix K n

theorem radix_sum (K n : ℕ) : K*(radix K n).sum + 1 = (K+1)^n := by
  induction n with
  | zero => simp [radix]
  | succ n ih =>
    simp only [radix,List.sum_cons,mul_add,pow_succ]
    nlinarith

theorem radix_full (K n : ℕ) : Full K (radix K n) := by
  induction n with
  | zero =>
    intro y hy
    simp [radix] at hy
    subst y
    exact Digit.zero
  | succ n ih => exact extend ih (by positivity) (radix_sum K n).symm.le

theorem block {K m n : ℕ} (lo : (K+1)^n < K*m+1)
    (hi : K*m+1 ≤ (K+1)^(n+1)) :
    ∃ l : List ℕ, l.length = n+1 ∧ l.sum = m ∧ 1 ∈ l ∧
      (∀ w ∈ l, 0 < w) ∧ Full K l := by
  have hp : 0 < K := by
    by_contra! h
    have : K = 0 := by omega
    simp [this] at lo
  have lt : (radix K n).sum < m := by
    rw [← radix_sum] at lo
    exact lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right lo) (Nat.zero_le _)
  let w := m-(radix K n).sum
  have hw : 0 < w := by unfold w; omega
  have hgw : w ≤ (K+1)^n := by
    rw [pow_succ] at hi
    have hsum := radix_sum K n
    apply le_of_mul_le_mul_left _ hp
    have hw' : w+(radix K n).sum = m := by unfold w; omega
    nlinarith [congrArg (K * ·) hw']
  have basic (j : ℕ) : (radix K j).length = j ∧ (∀ v ∈ radix K j, 0 < v) := by
    induction j with
    | zero => simp [radix]
    | succ j ih =>
      simp only [radix,List.length_cons,ih.1,true_and]
      intro v hv
      rcases List.mem_cons.mp hv with h|h
      · subst v; positivity
      · exact ih.2 v h
  refine ⟨w :: radix K n,by simp [(basic n).1],?_,?_,?_,extend (radix_full K n) hw
    (by rw [radix_sum]; exact hgw)⟩
  · rw [List.sum_cons]; exact Nat.sub_add_cancel lt.le
  · by_cases hn : n = 0
    · subst n; simp at hgw; exact List.mem_cons.mpr (Or.inl (by omega))
    · have aux (j : ℕ) : 1 ∈ radix K (j+1) := by
        induction j with
        | zero => simp [radix]
        | succ j ih => exact List.mem_cons.mpr (Or.inr ih)
      cases n with
      | zero => contradiction
      | succ j => exact List.mem_cons.mpr (Or.inr (aux j))
  · intro v hv
    rcases List.mem_cons.mp hv with h|h
    · exact h.symm ▸ hw
    · exact (basic n).2 v h

/-- Count across disjoint layer labels. The estimate on individual
fibers is an input, for example from Andrews after residue subdivision. -/
theorem slice {X Y : Type} [Fintype Y] [DecidableEq Y] (s : Finset X) (layer : X → Y)
    (b : ℝ) (h : ∀ y, ((s.filter fun x => layer x = y).card : ℝ) ≤ b) :
    (s.card : ℝ) ≤ Fintype.card Y * b := by
  have he := card_eq_sum_card_fiberwise (s:=s) (t:=univ) (f:=layer)
    (fun x _ => mem_univ _)
  rw [he,Nat.cast_sum]
  simpa using sum_le_sum (s := univ) fun y _ => h y

/-- Selecting the same projected vertex twice forces equal optimizer sets,
when each listed optimizer is optimal on both interiors whenever tied. -/
theorem distinct {R V T : Type} (rep : R → V) (atPt : R → T)
    (value : V → T → ℝ) (face : R → Set V)
    (separate : Function.Injective face)
    (tie : ∀ r v, v ∈ face r → ∀ t, value v t = value (rep r) t)
    (exactFace : ∀ r v, v ∈ face r ↔ value v (atPt r) = value (rep r) (atPt r)) :
    Function.Injective rep := by
  intro r s eq
  apply separate
  ext v
  constructor
  · intro h; rw [exactFace, tie r v h,eq]
  · intro h; rw [exactFace, tie s v h,eq]
end Grid
