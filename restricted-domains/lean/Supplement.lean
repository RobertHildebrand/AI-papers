import Extremes
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

theorem digit_range {K m : ℕ} {l : List ℕ} (h : Block K m l) (y : ℕ) :
    (∃ u : Fin l.length → ℕ, (∀ k, u k ≤ K) ∧ ∑ k, l.get k * u k = y) ↔ y ≤ K*m := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [← h.1,← list_total,mul_comm,sum_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hu i)
  intro hy
  exact digits (h.2.2.2.1 y (h.1.symm ▸ hy))

theorem width_min {K : ℕ} (hk : 0 < K) (m n : ℕ) :
    width K m ≤ n ↔ K*m+1 ≤ (K+1)^n := by
  by_cases h : m = 0
  · subst m; simp [width,one_le_pow₀ (show 1 ≤ K+1 by omega)]
  have hp : 1 < K+1 := by omega
  rw [width,if_neg h,Nat.succ_le_iff,Nat.succ_le_iff]
  constructor
  · intro hn
    exact (Nat.lt_pow_succ_log_self hp (K*m)).trans_le
      (Nat.pow_le_pow_right (by omega) hn)
  intro hn
  by_contra! hh
  exact hn.not_ge ((Nat.pow_le_pow_right (by omega) hh).trans
    (Nat.pow_log_le_self _ (by positivity)))

omit [DecidableEq I] in
theorem roof {X : Type} (a w : I → ℝ) (u : X → I → ℝ) (z : X → ℤ) (x : X)
    (h : ∀ y, x ≠ y → score a w (u x) (u y) (z y) < score a w (u x) (u x) (z x))
    (y : X) (t : ℤ) (ht : t ≤ z y) (ne : x ≠ y ∨ t ≠ z y) :
    score a w (u x) (u y) t < score a w (u x) (u x) (z x) := by
  by_cases e : x = y
  · subst y; have hh : t < z x := lt_of_le_of_ne ht (ne.resolve_left (by simp))
    unfold score; linarith [show (t:ℝ) < (z x:ℝ) by exact_mod_cast hh]
  have hh := h y e
  unfold score at *
  linarith [show (t:ℝ) ≤ (z y:ℝ) by exact_mod_cast ht]

def irreducibles (Q : J → ℕ) (P : Set (J → ℝ)) :=
  (rect Q).filter fun x => x ∈ P ∧ NoStep P x

theorem all_irred {H : ℕ} {q : I → ℕ} {C : ℝ} (ha : Andrews (Fintype.card I+1) C)
    (P : Set (Option I → ℝ)) (hp : Convex ℝ P) (s : Finset I) :
    ((irreducibles (sides q H) P).card:ℝ) ≤
      ((Fintype.card I:ℝ)+1)^(Fintype.card I+1)*(C*cost q H s) := by
  let A := irreducibles (sides q H) P
  choose u bd he using fun x : ↥A => (mem_rect _).mp (mem_filter.mp x.property).1
  rw [← Fintype.card_coe]
  apply irred_count ha P hp u _ _ _ bd s
  · intro x y h
    exact Subtype.ext ((he x).symm.trans ((congrArg emb h).trans (he y)))
  · intro x; rw [he]; exact (mem_filter.mp x.property).2.1
  · intro x; rw [he]; exact (mem_filter.mp x.property).2.2

theorem irred_witness (Q : J → ℕ) :
    ∃ B ⊆ rect Q, vnum (rect Q) ≤ (irreducibles Q (hull B)).card := by
  obtain ⟨B,hb,he,hc⟩ := (vertex_max (rect Q)).1
  rw [← hc]
  exact ⟨B,hb,card_le_card fun x hx => mem_filter.mpr
    ⟨hb hx,gen_mem hx,vertex_irred (mem_filter.mp (he hx)).2⟩⟩
end Grid

namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem longest (q : I → ℕ) (s t : Finset I) (hc : s.card = t.card)
    (h : ∀ i ∈ s, ∀ j ∉ s, q j ≤ q i) :
    ∏ i ∈ t, (q i:ℝ) ≤ ∏ i ∈ s, (q i:ℝ) := by
  have he : (s \ t).card = (t \ s).card := by
    have a := card_sdiff_add_card_inter s t
    have b := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at b
    omega
  rw [← prod_inter_mul_prod_diff t s,← prod_inter_mul_prod_diff s t,inter_comm t s]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hn : (s \ t).Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image _ q hn
    calc
      _ ≤ ∏ _j ∈ t \ s, (q i:ℝ) := prod_le_prod (fun _ _ => by positivity)
        fun j hj => Nat.cast_le.mpr (h i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).2)
      _ = ∏ _j ∈ s \ t, (q i:ℝ) := by rw [prod_const,prod_const,he]
      _ ≤ _ := prod_le_prod (fun _ _ => by positivity) fun j hj => Nat.cast_le.mpr (hmin j hj)
  have e := not_nonempty_iff_eq_empty.mp hn
  have e' := card_eq_zero.mp (he.symm.trans (by rw [e,card_empty]))
  simp [e,e']

omit [Fintype I] [DecidableEq I] in
theorem scale_bounds {H : ℕ} (hh : 1 ≤ H) (q : I → ℕ) (hm : ∀ i, q i ≤ H)
    (s : Finset I) (hs : ∀ t, scale q H t ≤ scale q H s) :
    (H:ℝ) ≤ scale q H s ^ 2 ∧ scale q H s ≤ H := by
  have hp : 0 ≤ scale q H ∅ := by unfold scale; positivity
  have low := pow_le_pow_left₀ hp (hs ∅) 2
  have e := scale_pow q H ∅
  simp at e
  rw [e] at low
  refine ⟨low,?_⟩
  by_contra! h
  have g := pow_lt_pow_left₀ h (by positivity) (show s.card+2 ≠ 0 by omega)
  rw [scale_pow] at g
  have ub : ∏ i ∈ s, (q i:ℝ) ≤ (H:ℝ)^s.card := by
    simpa using prod_le_prod (s:=s) (f:=fun i => (q i:ℝ)) (g:=fun _ => (H:ℝ))
      (fun _ _ => by positivity) (fun i _ => Nat.cast_le.mpr (hm i))
  apply g.not_ge
  rw [pow_succ',pow_succ]
  exact mul_le_mul_of_nonneg_left (ub.trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hh))) (by positivity)
end Grid
