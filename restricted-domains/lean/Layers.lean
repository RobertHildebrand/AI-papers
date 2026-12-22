import Andrews
open Finset
noncomputable section
namespace Grid
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

def sides (q : I → ℕ) (H : ℕ) : Option I → ℕ
  | none => H
  | some i => q i

/-- No dimensional assumption on any projected layer. -/
theorem layer_count {q : I → ℕ} {H : ℕ} {C : ℝ}
    (ha : Andrews (Fintype.card I+1) C)
    (u : X → Option I → ℕ) (bd : ∀ x i, u x i < sides q H i)
    (sep : strict u) (s : Finset I) :
    (Fintype.card X : ℝ) ≤ C * cost q H s := by
  classical
  let Y := (i : ↥(sᶜ : Finset I)) → Fin (q i.val)
  let f : X → Y := fun x i => ⟨u x (some i.val),bd x _⟩
  rw [← card_univ]
  apply cut_upper q H s univ f C
  · have he : Fintype.card Y = ∏ i ∈ sᶜ, q i := by
      simp only [Y,Fintype.card_pi,Fintype.card_fin]
      exact (prod_subtype (sᶜ : Finset I) (fun _ => Iff.rfl) q).symm
    rw [he,Nat.cast_prod,volume,← prod_compl_mul_prod s (fun i => (q i:ℝ))]
    ring
  intro y
  let T := univ.filter (fun x => f x = y)
  let v := fun (x : ↥T) (i : Option ↥s) => u x.val (i.map Subtype.val)
  let w := fun i : Option ↥s => sides q H (i.map Subtype.val)
  have hs : strict v := by
    intro x
    obtain ⟨a,h⟩ := sep x.val
    refine ⟨fun i => a (i.map Subtype.val), fun z hne => ?_⟩
    have hh := h z.val (fun e => hne (Subtype.ext e))
    have eq : f x.val = f z.val :=
      (mem_filter.mp x.property).2.trans (mem_filter.mp z.property).2.symm
    let F := fun (t : ↥T) i => a (some i) * (u t.val (some i) : ℝ)
    have hc : ∑ i ∈ sᶜ, F x i = ∑ i ∈ sᶜ, F z i := by
      refine sum_congr rfl fun i hi => ?_
      have hh : u x.val (some i) = u z.val (some i) :=
        congrArg Fin.val (congrFun eq ⟨i,hi⟩)
      simp only [F,hh]
    have split (t : ↥T) : value a (u t.val) =
        value (fun i : Option ↥s => a (i.map Subtype.val)) (v t) + ∑ i ∈ sᶜ, F t i := by
      unfold value
      rw [Fintype.sum_option,Fintype.sum_option,add_assoc,← sum_add_sum_compl s (F t)]
      rw [sum_subtype s (p:=fun i => i ∈ s) (fun _ => Iff.rfl) (F t)]
      rfl
    rw [split x,split z,hc] at hh
    exact lt_of_add_lt_add_right hh
  have hj : Fintype.card (Option ↥s) ≤ Fintype.card I + 1 := by
    rw [Fintype.card_option,Fintype.card_coe]; exact Nat.succ_le_succ (card_le_univ s)
  have h := box_andrews ha hj w v (fun x i => bd x.val _) hs
  have he : (∏ i, (w i : ℝ)) = H * ∏ i ∈ s, (q i:ℝ) := by
    rw [Fintype.prod_option,prod_subtype s (p:=fun i => i ∈ s) (fun _ => Iff.rfl)]
    rfl
  rw [he,Fintype.card_option,Fintype.card_coe,Fintype.card_coe] at h
  exact h

theorem from_andrews {q : I → ℕ} {H : ℕ} {C : ℝ}
    (ha : Andrews (Fintype.card I+1) C)
    (A : Finset (Point q H)) (sep : Separated A) (s : Finset I) :
    (A.card:ℝ) ≤ C * cost q H s := by
  classical
  let u := fun x : ↥A => coords x.val
  rw [← Fintype.card_coe]
  apply layer_count ha u _ _ s
  · rintro x (_|i)
    · exact x.val.2.isLt
    · exact (x.val.1 i).isLt
  · intro x
    obtain ⟨a,b,h⟩ := sep x.val x.property
    let c : Option I → ℝ := fun j => Option.elim j b a
    have heq (y : ↥A) : value c (u y) = lin a b y.val := by
      unfold value; rw [Fintype.sum_option]; rfl
    refine ⟨c,fun y hne => ?_⟩
    rw [heq,heq]
    exact h y.val y.property (fun e => hne (Subtype.ext e))
end Grid
