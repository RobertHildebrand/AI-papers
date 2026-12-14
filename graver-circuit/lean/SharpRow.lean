import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The CRT family, stated using subidentities of a positive partition identity. -/
namespace SharpRow
open Finset
def mass (S : Finset ℕ) := ∏ p ∈ S, p
def co (S : Finset ℕ) (p : ℕ) := ∏ q ∈ S.erase p, q
def scale (S : Finset ℕ) := mass S + 1
def total (S : Finset ℕ) := ∑ p ∈ S, co S p
def special (S : Finset ℕ) := scale S * (mass S + total S)
def ordinary (S : Finset ℕ) (p : ℕ) := scale S * scale S * co S p
def copies (S : Finset ℕ) := scale S * (1 + ∑ p ∈ S, (scale S - co S p))
def balanced (S : Finset ℕ) (e : ℕ) (x : ℕ → ℕ) (h : ℕ) :=
  e * special S + ∑ p ∈ S, x p * ordinary S p = h * mass S
def primeSet (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

theorem co_factor {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    p * co S p = mass S := Finset.mul_prod_erase S id hp

theorem mass_pos {S : Finset ℕ} (hs : primeSet S) : 0 < mass S :=
  Finset.prod_pos (fun p hp => (hs p hp).pos)

theorem co_le {S : Finset ℕ} (hs : primeSet S) {p : ℕ} (hp : p ∈ S) :
    co S p ≤ mass S := by
  have h := co_factor hp
  have := (hs p hp).two_le
  nlinarith

theorem full_balance {S : Finset ℕ} (hs : primeSet S) :
    balanced S 1 (fun p => p-1) (copies S) := by
  have term (p : ℕ) (hp : p ∈ S) :
      scale S * co S p + (p-1) * ordinary S p =
      scale S * (scale S - co S p) * mass S := by
    have h1 : p-1+1=p := by have := (hs p hp).two_le; omega
    have h2 : scale S - co S p + co S p = scale S := by
      have := co_le hs hp; unfold scale; omega
    have h3 := co_factor hp
    unfold ordinary scale at *
    nlinarith only [congrArg (fun x => x * (mass S + 1) * (mass S + 1) * co S p) h1,
      congrArg (fun x => x * (mass S + 1) * mass S) h2,
      congrArg (fun x => x * (mass S + 1) * (mass S + 1)) h3]
  unfold balanced copies special total
  simp only [one_mul, Nat.mul_add, Finset.mul_sum, Nat.mul_one, Nat.add_mul, Finset.sum_mul,
    add_assoc, ← Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl term)

theorem subidentity {S : Finset ℕ} (hs : primeSet S) {e h : ℕ} {x : ℕ → ℕ}
    (he : e ≤ 1) (hx : ∀ p ∈ S, x p < p) (hb : balanced S e x h) :
    (e=0 ∧ (∀ p ∈ S, x p=0) ∧ h=0) ∨
    (e=1 ∧ (∀ p ∈ S, x p=p-1) ∧ h=copies S) := by
  have gate (p : ℕ) (hp : p ∈ S) : p ∣ x p + e := by
    letI : Fact (Nat.Prime p) := ⟨hs p hp⟩
    have m0 : (mass S : ZMod p) = 0 := by
      apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2
      exact ⟨_, (co_factor hp).symm⟩
    have t1 : (scale S : ZMod p) = 1 := by simp [scale, m0]
    have off (j : ℕ) (hj : j ∈ S) (ne : j ≠ p) : (co S j : ZMod p) = 0 := by
      apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2
      exact Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨Ne.symm ne,hp⟩)
    have diag : (co S p : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_zmod_eq_zero_iff_dvd]
      apply (Nat.prime_iff.mp (hs p hp)).not_dvd_finset_prod
      intro j hj hd
      have hmem := Finset.mem_erase.mp hj
      exact hmem.1 ((Nat.prime_dvd_prime_iff_eq (hs p hp) (hs j hmem.2)).mp hd).symm
    have u : (total S : ZMod p) = (co S p : ZMod p) := by
      unfold total
      push_cast
      exact Finset.sum_eq_single_of_mem p hp off
    unfold balanced at hb
    have eqn := congrArg (fun a : ℕ => (a : ZMod p)) hb
    push_cast at eqn
    have ss : (∑ j ∈ S, (x j : ZMod p) * (ordinary S j : ZMod p)) =
        (x p : ZMod p) * (co S p : ZMod p) := by
      rw [Finset.sum_eq_single_of_mem p hp]
      · simp [ordinary,t1]
      · intro j hj ne; simp [ordinary,off j hj ne]
    rw [ss] at eqn
    simp [special,t1,m0,u, ← add_mul] at eqn
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    rcases eqn with hh | hh
    · simpa [add_comm] using hh
    · contradiction
  have close (a b : ℕ) (ha : a * mass S = b * mass S) : a=b :=
    Nat.eq_of_mul_eq_mul_right (mass_pos hs) ha
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
  · have H (p : ℕ) (hp : p ∈ S) : x p = 0 := by
      have d := gate p hp
      simp only [add_zero] at d
      exact Nat.eq_zero_of_dvd_of_lt d (hx p hp)
    refine Or.inl ⟨rfl,H,close _ _ ?_⟩
    have hz : (∑ p ∈ S, x p * ordinary S p) = 0 := Finset.sum_eq_zero (fun p hp => by rw [H p hp, zero_mul])
    unfold balanced at hb
    simpa only [zero_mul, hz, add_zero] using hb.symm
  · have H (p : ℕ) (hp : p ∈ S) : x p = p-1 := by
      have d := gate p hp
      have := Nat.le_of_dvd (Nat.succ_pos _) d
      have := hx p hp
      omega
    refine Or.inr ⟨rfl,H,close _ _ ?_⟩
    exact hb.symm.trans ((congrArg (_ + ·) (Finset.sum_congr rfl
      (fun p hp => congrArg (· * ordinary S p) (H p hp)))).trans (full_balance hs))

def row (S : Finset ℕ) := insert (mass S) (insert (special S) (S.image (ordinary S)))
def circuit (a b : ℕ) := (a+b) / a.gcd b
def bound (S : Finset ℕ) := special S + mass S

theorem many_primes (k lo : ℕ) : ∃ S : Finset ℕ,
    S.card=k ∧ primeSet S ∧ ∀ p ∈ S, lo ≤ p := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp [primeSet],by simp⟩
  | succ k ih =>
    obtain ⟨S,hc,hs,hl⟩ := ih
    obtain ⟨p,hp,hP⟩ := Nat.exists_infinite_primes (max lo (S.sup id + 1))
    have hn : p ∉ S := by
      intro hm
      have h := Finset.le_sup (f := id) hm
      simp at h
      omega
    refine ⟨insert p S,by simp [hn,hc],?_,?_⟩
    · intro a ha; rcases Finset.mem_insert.mp ha with rfl | h
      · exact hP
      · exact hs _ h
    · intro a ha; rcases Finset.mem_insert.mp ha with rfl | h
      · omega
      · exact hl _ h

theorem budget {S : Finset ℕ} {P : ℕ} (large : ∀ p ∈ S, P ≤ p) :
    P * total S ≤ S.card * mass S := by
  unfold total
  rw [Finset.mul_sum]
  have H := Finset.sum_le_sum (s := S) (g := fun _ => mass S)
    (fun p hp => (Nat.mul_le_mul_right (co S p) (large p hp)).trans_eq (co_factor hp))
  simpa using H

private theorem divBound (d a b : ℕ) (hd : 0 < d) (_ha : 0 < a) :
    circuit (d*a) (d*b) ≤ a+b := by
  unfold circuit
  rw [← Nat.mul_add, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hd]
  exact Nat.div_le_self _ _

theorem circuit_bound {S : Finset ℕ} (hs : primeSet S) {a b : ℕ}
    (ha : a ∈ row S) (hb : b ∈ row S) (hn : a ≠ b) : circuit a b ≤ bound S := by
  have hm := mass_pos hs
  have ht : 0 < scale S := Nat.succ_pos _
  have H₁ (p : ℕ) (hp : p ∈ S) : circuit (mass S) (ordinary S p) ≤ bound S := by
    have f := co_factor hp
    have u : 0 < co S p := by by_contra! H; simp [Nat.eq_zero_of_le_zero H] at f; omega
    have pu : p ≤ mass S := by nlinarith
    have us : co S p ≤ total S := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
    have h := divBound (co S p) p (scale S * scale S) u (hs p hp).pos
    calc
      circuit (mass S) (ordinary S p) = circuit (co S p*p) (co S p*(scale S*scale S)) := by
        rw [← f]; unfold ordinary; ac_rfl
      _ ≤ _ := h
      _ ≤ bound S := by unfold bound special scale; nlinarith
  have H₂ (p : ℕ) (hp : p ∈ S) : circuit (special S) (ordinary S p) ≤ bound S := by
    have h := divBound (scale S) (mass S+total S) (scale S*co S p) ht (by omega)
    rw [← Nat.mul_assoc] at h
    exact h.trans (by have := co_le hs hp; unfold bound special scale; nlinarith)
  have H₃ (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S) :
      circuit (ordinary S p) (ordinary S q) ≤ bound S := by
    have h := divBound (scale S*scale S) (co S p) (co S q) (Nat.mul_pos ht ht)
      (by have := co_factor hp; by_contra! H; simp [Nat.eq_zero_of_le_zero H] at *; omega)
    exact h.trans (by have := co_le hs hp; have := co_le hs hq; unfold bound special scale; nlinarith)
  have H₀ : circuit (mass S) (special S) ≤ bound S := by
    unfold circuit bound; rw [Nat.add_comm]; exact Nat.div_le_self _ _
  have sym (v w : ℕ) : circuit v w = circuit w v := by simp [circuit,Nat.gcd_comm,Nat.add_comm]
  simp only [row,mem_insert,mem_image] at ha hb
  rcases ha with rfl | rfl | ⟨p,hp,rfl⟩ <;> rcases hb with rfl | rfl | ⟨q,hq,rfl⟩
  all_goals first | exact (hn rfl).elim | exact H₀ | exact H₁ _ hq | exact H₂ _ hq |
    exact H₃ _ _ hp hq | exact (sym _ _).le.trans H₀ |
    exact (sym _ _).le.trans (H₁ _ hp) | exact (sym _ _).le.trans (H₂ _ hp)

theorem copy_identity (S : Finset ℕ) (hs : primeSet S) :
    copies S + scale S * total S = scale S * (1+S.card * scale S) := by
  unfold copies total
  rw [← Nat.mul_add, Nat.add_assoc, ← Finset.sum_add_distrib]
  congr 2
  have h := Finset.sum_congr (show S = S from rfl) (g := fun _ => scale S)
    (fun p hp => Nat.sub_add_cancel (show co S p ≤ scale S by have := co_le hs hp; unfold scale; omega))
  simpa using h

theorem row_card {S : Finset ℕ} (hs : primeSet S) (hk : 2 ≤ S.card)
    (small : total S ≤ mass S) : (row S).card=S.card+2 := by
  have hm := mass_pos hs
  have ht : 0 < scale S := Nat.succ_pos _
  have two (p : ℕ) (hp : p ∈ S) : 2 ≤ co S p := by
    have hn : (S.erase p).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hp]; omega
    obtain ⟨q,hq⟩ := hn
    have hq' := (Finset.mem_erase.mp hq).2
    have h := Finset.dvd_prod_of_mem id hq
    have hu : 0 < co S p := Finset.prod_pos (fun a ha => (hs a (mem_erase.mp ha).2).pos)
    exact (hs q hq').two_le.trans (Nat.le_of_dvd hu h)
  have sep (p : ℕ) (hp : p ∈ S) : special S < ordinary S p := by
    unfold special ordinary
    rw [Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ ht
    have t := two p hp
    unfold scale
    nlinarith
  have h0 : mass S < special S := by unfold special scale; nlinarith
  have hi : Set.InjOn (ordinary S) (↑S) := by
    intro i hi j hj he
    have hc := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ht ht) he
    have f := co_factor hi
    have g := co_factor hj
    rw [hc] at f
    exact Nat.eq_of_mul_eq_mul_right (by have := two j hj; omega) (f.trans g.symm)
  have ho : special S ∉ S.image (ordinary S) := by
    intro h; obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h; have := sep i hi; omega
  have hb : mass S ∉ insert (special S) (S.image (ordinary S)) := by
    intro h; rcases Finset.mem_insert.mp h with e | h
    · omega
    · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h; have := sep i hi; omega
  simp [row, hb,ho,Finset.card_image_iff.mpr hi]

/-- A natural-number form of the epsilon lower bound.
For any denominator n the exhibited indecomposable relation has at least
(k-1/n) times the circuit benchmark (in fact its negative coordinate does). -/
theorem sharp_witness (k n : ℕ) (hk : 2 ≤ k) (hn : 0 < n) :
    ∃ S : Finset ℕ, primeSet S ∧ S.card=k ∧ (row S).card=k+2 ∧
      balanced S 1 (fun p => p-1) (copies S) ∧
      (∀ e x h, e ≤ 1 → (∀ p ∈ S, x p < p) → balanced S e x h →
        (e=0 ∧ (∀ p ∈ S, x p=0) ∧ h=0) ∨
        (e=1 ∧ (∀ p ∈ S, x p=p-1) ∧ h=copies S)) ∧
      (∀ a ∈ row S, ∀ b ∈ row S, a≠b → circuit a b ≤ bound S) ∧
      0 < bound S ∧ n*k*bound S ≤ n*copies S + bound S := by
  let R := 2*n*(k+1)
  obtain ⟨S,hc,hs,hl⟩ := many_primes k (R*k) 
  have hm := mass_pos hs
  have hR : 1 ≤ R := by dsimp [R]; nlinarith
  have hK : 0 < k := by omega
  have bu := budget hl
  rw [hc, Nat.mul_comm R k, Nat.mul_assoc] at bu
  have small' := Nat.le_of_mul_le_mul_left bu hK
  have small : total S ≤ mass S := by nlinarith
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have pf := co_factor hp
  have pp : p ≤ mass S := Nat.le_of_dvd hm ⟨_,pf.symm⟩
  have ht : 2*n*k ≤ scale S := by have := hl p hp; dsimp [R,scale] at *; nlinarith
  have iden := copy_identity S hs
  rw [hc] at iden
  refine ⟨S,hs,hc,(row_card hs (by omega) small).trans (by rw [hc]),full_balance hs,
    fun _ _ _ => subidentity hs, fun _ ha _ hb => circuit_bound hs ha hb,?_,?_⟩
  · unfold bound; omega
  · have a := Nat.mul_le_mul_left (scale S) small'
    have b := Nat.mul_le_mul_right (mass S) ht
    have c := congrArg (n * ·) iden
    dsimp [R] at a
    unfold bound special
    unfold scale at *
    nlinarith only [a,b,c,Nat.zero_le (total S),Nat.zero_le (n*k*(mass S+1)),
      Nat.zero_le (n*(mass S+1)),Nat.zero_le (mass S*total S),Nat.zero_le (mass S)]

#print axioms sharp_witness
end SharpRow
