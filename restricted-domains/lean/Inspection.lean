import Budget
open Finset
noncomputable section
namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 2000000
def checkPair {B : ℕ} (H : ℕ) (same : Prop) (v a b : Calc B) :=
  0 ≤ (runQ v).1 ∧ (runQ v).1 < (H:ℤ)*(runQ v).2 ∧
    (¬ same → (runQ a).1*(runQ b).2 < (runQ b).1*(runQ a).2)

theorem integer_inspection (q : I → ℕ) {H B bits : ℕ}
    (hh : 8 ≤ H) (hq : ∀ i, 0 < q i) (hm : ∀ i, q i ≤ H)
    (cb : 8*(Fintype.card I+1) ≤ B) (hb : H ≤ B) (pb : p ≤ B) (hw : B ≤ 2^bits)
    (s : Sample I (ZMod p)) (x : Pts (cols q (boxC I))) :
    let n := 16+33*Fintype.card I
    let w := 2*(bits*n+1)+1
    x ∈ scanSet q H (boxC I) s ↔
    ∀ y : Pts (cols q (boxC I)), ∃ v a b : Calc B,
      Safe (bits*n+1) v ∧ Safe (bits*n+1) a ∧ Safe (bits*n+1) b ∧
      charge w v + charge w a + charge w b + 10*w^2 ≤ price (Fintype.card I) bits ∧
      meaning v = (searchZ ((H:ℝ)/2) (units q (8*(Fintype.card I+1)) H)
        (fun z : Pts (cols q (boxC I)) => fun i => (z i).val) s x:ℝ) ∧
      (let u := fun z : Pts (cols q (boxC I)) => fun i => (z i).val
       let f := units q (8*(Fintype.card I+1)) H
       let z := searchZ ((H:ℝ)/2) f u s
       meaning a = score (tilt s) f (emb (u x)) (emb (u y)) (z y) ∧
       meaning b = score (tilt s) f (emb (u x)) (emb (u x)) (z x)) ∧
      checkPair H (x=y) v a b := by
  intro n w
  let X := Pts (cols q (boxC I))
  let u := fun z : X => fun i => (z i).val
  let f := units q (8*(Fintype.card I+1)) H
  let z := searchZ ((H:ℝ)/2) f u s
  let t := fun y => score (tilt s) f (emb (u x)) (emb (u y)) (z y)
  have big : 2 ≤ B := by omega
  have hC : ((8*(Fintype.card I+1):ℕ):ℝ) = boxC I := by simp [boxC]
  have hu (y : X) (i) : u y i ≤ B := by
    have cp : 1 < boxC I := by unfold boxC; have := Nat.cast_nonneg (α:=ℝ) (Fintype.card I);linarith
    have qi : 0 < (q i:ℝ) := by exact_mod_cast hq i
    have h : cols q (boxC I) i ≤ q i := (Nat.floor_lt
      (div_nonneg qi.le (by linarith : 0 ≤ boxC I))).mpr (div_lt_self qi cp)
    exact (y i).isLt.le.trans (h.trans ((hm i).trans hb))
  have builds := scan_arithmetic big hb (by positivity) cb pb q hq
    (fun i => (hm i).trans hb) u hu s x
  have test (v a b : Calc B) (y : X) (ev : meaning v = z x)
      (ea : meaning a = t y) (eb : meaning b = t x) :
      checkPair H (x=y) v a b ↔ (0 ≤ z x ∧ z x < H) ∧ (x ≠ y → t y < t x) := by
    obtain ⟨hp,he⟩ := runQ_correct v
    have pos : (0:ℝ) < (runQ v).2 := by exact_mod_cast hp
    have eq : ((runQ v).1:ℝ) = z x * ((runQ v).2:ℝ) := (div_eq_iff pos.ne').mp (he.symm.trans ev)
    have eq' : (runQ v).1 = z x * ((runQ v).2:ℤ) := by exact_mod_cast eq
    have pp : (0:ℤ) < (runQ v).2 := by exact_mod_cast hp
    unfold checkPair
    rw [← compare_exact,ea,eb,eq',mul_lt_mul_iff_left₀ pp,
      mul_nonneg_iff_of_pos_right pp,and_assoc]
  have hset : x ∈ scanSet q H (boxC I) s ↔ (0 ≤ z x ∧ z x < H) ∧ ∀ y, x ≠ y → t y < t x := by
    have ef : f = fun i => ((H:ℝ)/boxC I)/(q i:ℝ)^2 := by funext i; unfold f units; rw [hC]
    simp only [scanSet,mem_filter,mem_univ,true_and,t,z,ef,u]
    rfl
  rw [hset]
  constructor
  · rintro ⟨hz,ht⟩ y
    have hv : Built B n (z x) := by
      obtain ⟨e,hen,ee⟩ := (builds x).1
      exact ⟨e,by unfold n;omega,ee⟩
    obtain ⟨v,ev,sv,cv⟩ := costed_value big hw hv
    obtain ⟨a,ea,sa,ca⟩ := costed_value big hw (builds y).2
    obtain ⟨b,eb,sb,cc⟩ := costed_value big hw (builds x).2
    refine ⟨v,a,b,sv,sa,sb,?_,ev,⟨ea,eb⟩,(test v a b y ev ea eb).mpr ⟨hz,ht y⟩⟩
    change charge w a ≤ n*(4*w^2) at ca
    change charge w b ≤ n*(4*w^2) at cc
    change charge w v ≤ n*(4*w^2) at cv
    change _ ≤ (12*n+10)*w^2
    linarith
  · intro h
    have ok (y : X) : (0 ≤ z x ∧ z x < H) ∧ (x ≠ y → t y < t x) := by
      obtain ⟨v,a,b,_,_,_,_,ev,⟨ea,eb⟩,ht⟩ := h y
      exact (test v a b y ev ea eb).mp ht
    exact ⟨(ok x).1,fun y => (ok y).2⟩
end Grid
