import Circuit
open Finset
noncomputable section
namespace Grid
variable {I X : Type} [Fintype I] {B C H p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1000000
def units (q : I → ℕ) (C H : ℕ) := fun i => ((H:ℝ)/C)/(q i:ℝ)^2

theorem scan_arithmetic (hb : 2 ≤ B) (hh : H ≤ B) (hc : 0 < C) (cb : C ≤ B)
    (pb : p ≤ B) (q : I → ℕ) (hq : ∀ i, 0 < q i) (bq : ∀ i, q i ≤ B)
    (u : X → I → ℕ) (hu : ∀ x i, u x i ≤ B)
    (s : Sample I (ZMod p)) (x y : X) :
    let z := searchZ ((H:ℝ)/2) (units q C H) u s
    Built B (13+18*Fintype.card I) (z y:ℝ) ∧
    Built B (16+33*Fintype.card I)
      (score (tilt s) (units q C H) (emb (u x)) (emb (u y)) (z y)) := by
  intro z
  have hp := (Fact.out : p.Prime).pos
  have hv (a : ZMod p) := literal ((ZMod.val_lt a).le.trans pb)
  have two : Built B 1 2 := by simpa using literal hb
  have w (i) : Built B 4 (units q C H i) := by
    simpa only [units,pow_two,div_div,mul_assoc] using
      bdiv (bdiv (bdiv (literal hh) hc cb) (hq i) (bq i)) (hq i) (bq i)
  have base : Built B (4+14*Fintype.card I)
      (graph ((H:ℝ)/2) 0 (units q C H) (emb (u y))) := by
    have term (i) : Built B 13 ((0:I → ℝ) i * emb (u y) i -
        units q C H i * (emb (u y) i)^2) := by
      rw [pow_two]
      have bz : Built B 1 ((0:I → ℝ) i) := by simpa using literal (Nat.zero_le B)
      have v := literal (hu y i)
      exact bsub (m:=3) (n:=8) (bmul bz v) (bmul (w i) (bmul v v))
    have h2 : Built B 2 ((H:ℝ)/2) := by simpa using bdiv (literal hh) (by decide : 0 < 2) hb
    unfold graph
    convert badd h2 (bsum _ term univ) using 1
    simp; ring
  have ht : Built B (13+18*Fintype.card I) (z y:ℝ) := by
    have a := bfloor (bmul (literal pb) base)
    have b := bsum _ (fun i => bmul (hv (s.1 i)) (literal (hu y i))) univ
    have c := badd (badd a b) (hv s.2)
    let v := num (u y) ⌊(p:ℝ) * graph ((H:ℝ)/2) 0 (units q C H) (emb (u y))⌋ s
    have e : Built B (11+18*Fintype.card I) (v:ℝ) := by
      unfold v num
      push_cast
      convert c using 1
      simp; ring
    simpa [z,searchZ,v,emb,Int.floor_div_natCast,show 11+18*Fintype.card I+1+1 =
      13+18*Fintype.card I by omega] using bfloor (bdiv e hp pb)
  refine ⟨ht,?_⟩
  have term (i) := bmul (bsub (bdiv (hv (s.1 i)) hp pb)
    (bmul (bmul two (w i)) (literal (hu x i)))) (literal (hu y i))
  unfold score
  convert bsub ht (bsum _ term univ) using 1
  simp; ring
end Grid
