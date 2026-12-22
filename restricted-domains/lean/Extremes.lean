import Realize
import Gain
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {J I : Type} [Fintype J] [Fintype I] [DecidableEq I]
def vnum (A : Finset (J → ℝ)) := A.powerset.sup fun B => (outer B).card

theorem vertex_max (A : Finset (J → ℝ)) :
    (∃ B ⊆ A, B ⊆ outer B ∧ B.card = vnum A) ∧
    ∀ B ⊆ A, B ⊆ outer B → B.card ≤ vnum A := by
  have ub (B) (h : B ⊆ A) : (outer B).card ≤ vnum A :=
    le_sup (f:=fun S => (outer S).card) (mem_powerset.mpr h)
  refine ⟨?_,fun B h e => (card_le_card e).trans (ub B h)⟩
  obtain ⟨S,hS,hm⟩ := exists_max_image A.powerset (fun S => (outer S).card)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨outer S,Subset.trans (filter_subset _ _) (mem_powerset.mp hS),?_,
    le_antisymm (ub S (mem_powerset.mp hS)) (Finset.sup_le hm)⟩
  intro x hx
  obtain ⟨a,ha⟩ := (outer_spec (mem_filter.mp hx).1).mp hx
  exact (outer_spec hx).mpr ⟨a,fun y hy => ha y (mem_filter.mp hy).1⟩

theorem peeling_product {A : Finset (J → ℝ)} {n} (hr : Rounds A n) (B : Finset (J → ℝ)) :
    A.card ≤ n*vnum A ∧ n*vnum B ≤ (sums A B).card := by
  constructor
  · have h := round_lower hr (vnum A) (fun S hs => Nat.cast_le.mpr
      (le_sup (f:=fun R => (outer R).card) (mem_powerset.mpr hs)))
    exact_mod_cast h
  obtain ⟨S,hs,hv,he⟩ := (vertex_max B).1
  rw [← he]
  apply (sumset hr S hv).trans
  apply card_le_card
  apply image_mono
  intro x hx
  exact mem_product.mpr ⟨(mem_product.mp hx).1,hs (mem_product.mp hx).2⟩

def irSet (A : Finset (J → ℝ)) := A.filter fun x => NoStep (hull A) x

theorem grid_bounds {H : ℕ} {q : I → ℕ} (hH : 1 ≤ H) (hq : ∀ i, 0 < q i)
    (hm : ∀ i, q i ≤ H) {C : ℝ} (ha : Andrews (Fintype.card I+1) C) :
    ∃ s, (∀ t, cost q H s ≤ cost q H t) ∧
      cost q H s ≤ constD (Fintype.card I) * vnum (rect (sides q H)) ∧
      (∃ B ⊆ rect (sides q H), vnum (rect (sides q H)) ≤ (irSet B).card) ∧
      ∀ A ⊆ rect (sides q H), ((irSet A).card:ℝ) ≤
        ((Fintype.card I:ℝ)+1)^(Fintype.card I+1)*(C*cost q H s) := by
  obtain ⟨s,Y,hs,hy,hv,hc⟩ := lower_rect q hH hq hm
  refine ⟨s,hs,hc.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((vertex_max _).2 Y hy hv)) (by unfold constD; positivity)),?_,?_⟩
  · obtain ⟨B,hb,he,hc'⟩ := (vertex_max (rect (sides q H))).1
    rw [← hc']
    exact ⟨B,hb,card_le_card fun x hx => mem_filter.mpr
      ⟨hx,vertex_irred (mem_filter.mp (he hx)).2⟩⟩
  intro A hA
  choose u bd he using fun x : ↥(irSet A) => (mem_rect _).mp (hA (mem_filter.mp x.property).1)
  rw [← Fintype.card_coe]
  apply irred_count ha (hull A) (convex_convexHull ℝ _) u _ _ _ bd s
  · intro x y h
    exact Subtype.ext ((he x).symm.trans ((congrArg emb h).trans (he y)))
  · intro x; rw [he]; exact gen_mem (mem_filter.mp x.property).1
  · intro x; rw [he]; exact (mem_filter.mp x.property).2
end Grid

open Finset
namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]
omit [Fintype I] [DecidableEq I] in
theorem scale_gain (H : ℕ) (q : I → ℕ) (s : Finset I) :
    scale q H s ^ 2 = gainPow ((H:ℝ) * ∏ i ∈ s, (q i:ℝ)) ((s.card:ℝ)+1) := by
  rw [scale,gainPow,← Real.rpow_mul_natCast (by positivity)]
  push_cast
  congr 1
  rw [show (s.card:ℝ)+1+1 = s.card+2 by ring]
  ring

theorem cut_gains {H : ℕ} {q : I → ℕ} (hH : 1 ≤ H) (hq : ∀ i, 0 < q i)
    (hm : ∀ i, q i ≤ H) (s : Finset I) :
    let d := Fintype.card I + 1
    let k := (d+1)/2
    scale q H s ^ 2 ≤ (H:ℝ) * (H:ℝ)^expo d ∧
    scale q H s ^ 2 ≤ max (H:ℝ) (gainPow (volume q H) d) * (H:ℝ)^expo k := by
  intro d k
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hr : (1:ℝ) ≤ s.card+1 := by simp
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by unfold k d; omega)
  have hrd : (s.card:ℝ)+1 ≤ d := by exact_mod_cast Nat.succ_le_succ (card_le_univ s)
  have hd : (d:ℝ) ≤ 2*k := by exact_mod_cast (show d ≤ 2*k by unfold k; omega)
  have hs : (s.card:ℝ)+1 ≤ k ∨ (k:ℝ)+1 ≤ (s.card:ℝ)+1 := by
    exact_mod_cast (show s.card+1 ≤ k ∨ k+1 ≤ s.card+1 by omega)
  have hw : 0 < (H:ℝ) * ∏ i ∈ s, (q i:ℝ) :=
    mul_pos (by positivity) (prod_pos fun i _ => Nat.cast_pos.mpr (hq i))
  have hb : (H:ℝ) * ∏ i ∈ s, (q i:ℝ) ≤ (H:ℝ)^((s.card:ℝ)+1) := by
    rw [Real.rpow_add_one (by positivity),Real.rpow_natCast,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using prod_le_prod (s:=s) (f:=fun i => (q i:ℝ)) (g:=fun _ => (H:ℝ))
      (fun _ _ => by positivity) (fun i _ => Nat.cast_le.mpr (hm i))
  rw [scale_gain]
  refine ⟨base_gain hh hw.le hr hrd hb,combined_gain hh hw hr hk hd hrd hs hb ?_⟩
  unfold volume
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← prod_filter_mul_prod_filter_not univ (fun i => i ∈ s) (fun i => (q i:ℝ))]
  simp only [filter_mem_eq_inter,univ_inter]
  apply le_mul_of_one_le_right (by positivity)
  simpa using prod_le_prod (s:=univ.filter fun i => i ∉ s) (f:=fun _ => (1:ℝ))
    (g:=fun i => (q i:ℝ)) (fun _ _ => by norm_num) (fun i _ => by change (1:ℝ) ≤ q i; exact_mod_cast (show 1 ≤ q i from hq i))

theorem previous {V a b H : ℝ} (hv : 0 < V) (ha : 0 < a) (hb : 0 < b)
    (h : H = max a b) : V/H ≤ min (V/a) (2*V/b) ∧ min (V/a) (2*V/b) ≤ 2*V/H := by
  subst H
  have hv' : V ≤ 2*V := by linarith
  rcases le_total a b with e|e
  · rw [max_eq_right e]
    exact ⟨le_min (div_le_div_of_nonneg_left hv.le ha e)
      (div_le_div_of_nonneg_right hv' hb.le),min_le_right _ _⟩
  rw [max_eq_left e]
  exact ⟨le_min le_rfl ((div_le_div_of_nonneg_left hv.le hb e).trans
    (div_le_div_of_nonneg_right hv' hb.le)),
    (min_le_left _ _).trans (div_le_div_of_nonneg_right hv' ha.le)⟩
end Grid

namespace Grid
theorem ratios {V H M L T : ℝ} (hv : 0 < V) (hh : 0 < H) (hl : 0 < L) (ht : 0 < T)
    (m : V/H ≤ M ∧ M ≤ 2*V/H) :
    (T/H ≤ M/(V/T) ∧ M/(V/T) ≤ 2*(T/H)) ∧
    (T/max H L ≤ min M (V/L)/(V/T) ∧ min M (V/L)/(V/T) ≤ 2*(T/max H L)) := by
  have e (X : ℝ) (hx : 0 < X) (Y : ℝ) (hy : V/X ≤ Y ∧ Y ≤ 2*V/X) :
      T/X ≤ Y/(V/T) ∧ Y/(V/T) ≤ 2*(T/X) := by
    constructor
    · apply le_trans _ (div_le_div_of_nonneg_right hy.1 (by positivity : 0 ≤ V/T))
      exact le_of_eq (by field_simp)
    · apply le_trans (div_le_div_of_nonneg_right hy.2 (by positivity : 0 ≤ V/T))
      exact le_of_eq (by field_simp)
  refine ⟨e H hh M m,e _ (lt_max_of_lt_left hh) _ ?_⟩
  rcases le_total H L with h|h
  · rw [max_eq_right h]
    exact ⟨le_min ((div_le_div_of_nonneg_left hv.le hh h).trans m.1) le_rfl,
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (by linarith) hl.le)⟩
  rw [max_eq_left h]
  exact ⟨le_min m.1 (div_le_div_of_nonneg_left hv.le hl h),(min_le_left _ _).trans m.2⟩

open Finset
theorem witness {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (H : ℕ) (hh : 1 ≤ H) :
    let q := fun i => if i ∈ s then H else 2
    volume q H = (2:ℝ)^(sᶜ.card) * (H:ℝ)^(s.card+1) ∧
    scale q H s ^ 2 = (H:ℝ) * (H:ℝ)^expo ((s.card:ℝ)+1) := by
  intro q
  have p : ∏ i ∈ s, (q i:ℝ) = (H:ℝ)^s.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [q,hi]
  have p' : ∏ i ∈ sᶜ, (q i:ℝ) = (2:ℝ)^sᶜ.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [q,mem_compl.mp hi]
  constructor
  · rw [volume,← prod_mul_prod_compl s (fun i => (q i:ℝ)),p,p',pow_succ]
    ring
  rw [scale_gain,p,← pow_succ',← Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
  exact attain (by exact_mod_cast hh) (by simp)
end Grid
