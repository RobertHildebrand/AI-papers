import Budget
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1500000
theorem scan_output (q : I → ℕ) {H : ℕ} 
    (hq : ∀ i, 0 < q i)  {p : ℕ} [Fact p.Prime]
    (s : Sample I (ZMod p)) :
    let G := scanSet q H (boxC I) s
    ∃ v : ↥G → Option I → ℕ, (∀ x i, v x i < sides q H i) ∧
      strict v ∧ Function.Injective v := by
  intro G
  let u := fun x : Pts (cols q (boxC I)) => fun i => (x i).val
  let w := fun i => ((H:ℝ)/boxC I)/(q i:ℝ)^2
  let z := searchZ ((H:ℝ)/2) w u s
  let v := fun x : ↥G => fun i : Option I => Option.elim i (z x.val).toNat (u x.val)
  have ok (x : ↥G) : 0 ≤ z x.val ∧ z x.val < H := (mem_filter.mp x.property).2.1
  have cp : 1 < boxC I := by unfold boxC;have := Nat.cast_nonneg (α:=ℝ) (Fintype.card I);linarith
  refine ⟨v,?_,?_,?_⟩
  · intro x i
    cases i with
    | none =>
      change (z x.val).toNat < H
      have := ok x
      omega
    | some i =>
      have qi : 0 < (q i:ℝ) := by exact_mod_cast hq i
      have h : cols q (boxC I) i ≤ q i := (Nat.floor_lt
        (div_nonneg qi.le (by linarith : 0 ≤ boxC I))).mpr (div_lt_self qi cp)
      exact (x.val i).isLt.trans_le h
  · intro x
    let a := fun i => - (tilt s i - 2*w i*emb (u x.val) i)
    let b := fun j : Option I => Option.elim j (1:ℝ) a
    have e (y : ↥G) : value b (v y) =
        score (tilt s) w (emb (u x.val)) (emb (u y.val)) (z y.val) := by
      have eq : ((z y.val).toNat:ℝ) = z y.val := by exact_mod_cast Int.toNat_of_nonneg (ok y).1
      simp [value,Fintype.sum_option,b,v,a,score,emb,eq,sub_eq_add_neg]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨b,fun y h => ?_⟩
    rw [e,e]
    exact (mem_filter.mp x.property).2.2 y.val (fun he => h (Subtype.ext he))
  · intro x y h
    exact Subtype.ext (funext fun i => Fin.ext (congrFun h (some i)))
end Grid
