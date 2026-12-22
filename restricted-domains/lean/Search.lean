import RegionCount
import Mathlib.NumberTheory.Bertrand
noncomputable section
open Finset
namespace Grid
variable {I X : Type} [Fintype I] [Fintype X] {p : ℕ} [Fact p.Prime]

def searchZ (b : ℝ) (w : I → ℝ) (u : X → I → ℕ) (s : Sample I (ZMod p)) (x : X) :=
  num (u x) ⌊(p:ℝ) * graph b 0 w (fun i => u x i)⌋ s / (p:ℤ)

theorem sample_found {k H : ℕ} (hk : k ≤ p) (u : X → I → ℕ)
    (inj : Function.Injective u) (box : ∀ x i, u x i < p)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (b : ℝ)
    (N : X → Finset X) (irr : ∀ x, x ∉ N x)
    (sparse : ∀ x, (N x).card * ((k:ℝ)/p) ≤ (1:ℝ)/2)
    (far : ∀ i j, i ≠ j → j ∉ N i →
      (k:ℝ)/p ≤ gap w (fun l => u i l) (fun l => u j l))
    (rangeH : ∀ (s : Sample I (ZMod p)) i,
      graph (intercept b s) (tilt s) w (fun l => u i l) ∈ Set.Ico (0:ℝ) (H:ℝ)) :
    ∃ (z : X → ℤ) (G : Finset X) (a : I → ℝ),
      (∃ s : Sample I (ZMod p), z = searchZ b w u s ∧ a = tilt s) ∧
      (Fintype.card X : ℝ) * ((k:ℝ)/p/2) ≤ G.card ∧
      (∀ i, 0 ≤ z i ∧ z i < H) ∧
      ∀ i ∈ G, ∀ j, i ≠ j →
        score a w (fun l => u i l) (fun l => u j l) (z j) <
        score a w (fun l => u i l) (fun l => u i l) (z i) := by
  classical
  let U : X → I → ℝ := fun i l => u i l
  let x : X → I → ZMod p := fun i l => u i l
  let m : X → ℤ := fun i => ⌊(p:ℝ) * graph b 0 w (U i)⌋
  let z := fun (s : Sample I (ZMod p)) i => num (u i) (m i) s / (p:ℤ)
  let F := fun (s : Sample I (ZMod p)) i => graph (intercept b s) (tilt s) w (U i)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpr : (p:ℝ) ≠ 0 := by positivity
  have hxi : Function.Injective x := by
    intro i j h
    apply inj
    funext l
    have ht := congrArg ZMod.val (congrFun h l)
    simpa only [x,ZMod.val_natCast_of_lt (box i l), ZMod.val_natCast_of_lt (box j l)] using ht
  have aux (s : Sample I (ZMod p)) (i : X) (r : ℕ) (hr : r ≤ p) :
      (z s i : ℝ) ≤ F s i ∧
      (residue (x i) (m i : ZMod p) s ∈ small p r ↔ F s i - (z s i : ℝ) < (r:ℝ)/p) := by
    have he : (p:ℝ) * F s i - (num (u i) (m i) s : ℝ) =
        p * graph b 0 w (U i) - m i := num_err _ _ _ _ _
    have hl : (m i : ℝ) ≤ p * graph b 0 w (U i) := Int.floor_le _
    have hu : p * graph b 0 w (U i) < (m i : ℝ) + 1 := Int.lt_floor_add_one _
    have q := quantize hr (F s i) (num (u i) (m i) s) (by linarith) (by linarith)
    rw [num_mod] at q
    exact q
  have dens : (k:ℝ)/p * Fintype.card (ZMod p) = ((small p k).card : ℝ) := by
    rw [ZMod.card,small_card hk,div_mul_cancel₀ _ hpr]
  obtain ⟨s,G,hG,hscore⟩ := exposed x hxi (fun i => (m i : ZMod p)) N irr (small p k)
    _ dens (by positivity) sparse U w hw tilt (intercept b) z far
    (fun s i => (aux s i k hk).1) (fun s i => (aux s i k hk).2)
  refine ⟨z s,G,tilt s,⟨s,rfl,rfl⟩,hG,?_,hscore⟩
  intro i
  have ran : 0 ≤ F s i ∧ F s i < H := rangeH s i
  obtain ⟨hl,hr⟩ := aux s i p le_rfl
  rw [small_mem le_rfl,div_self hpr] at hr
  have hu := hr.mp (ZMod.val_lt _)
  have low : (-1:ℤ) < z s i := by
    have h : (-1:ℝ) < z s i := by linarith [ran.1]
    exact_mod_cast h
  have high : z s i < (H:ℤ) := by exact_mod_cast hl.trans_lt ran.2
  omega
end Grid

namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1400000
def searchCap (m : ℕ) := 2*(8*(m+1))*3^m
theorem prime_budget {H : ℕ} (h : 1 ≤ H) (m : ℕ) :
    ∃ p, Nat.Prime p ∧ searchCap m * H < p ∧ p ≤ 2 * (searchCap m * H) :=
  Nat.exists_prime_lt_and_le_two_mul _ (by unfold searchCap; positivity)

theorem bounded_search (q : I → ℕ) {H : ℕ} (hH : 8 ≤ H) (hq : ∀ i, 0 < q i)
    (hmax : ∀ i, q i ≤ H) (T : ℝ) (ht : 0 < T)
    (all : ∀ s : Finset I, (H:ℝ) * (∏ i ∈ s, (q i:ℝ)) ≤ T^(s.card+2))
    (att : ∃ s : Finset I, (H:ℝ) * (∏ i ∈ s, (q i:ℝ)) = T^(s.card+2))
    (htH : T ≤ H) (p : ℕ) [Fact p.Prime] (ph : searchCap (Fintype.card I)*H < p)
    (C : ℝ) (hc : C = 8*((Fintype.card I:ℝ)+1)) :
    ∃ (n : I → ℕ) (z : Pts n → ℤ) (G : Finset (Pts n)) (a w : I → ℝ),
      (∀ i, n i ≤ q i) ∧
      n = (fun i => spanCount (q i) C) ∧
      w = (fun i => ((H:ℝ)/C)/(q i:ℝ)^2) ∧
      (∃ s : Sample I (ZMod p), z = searchZ ((H:ℝ)/2) w
        (fun x : Pts n => fun i => (x i).val) s ∧ a = tilt s) ∧ (∀ x, 0 ≤ z x ∧ z x < H) ∧
      (H:ℝ)*(∏ i, (q i:ℝ))/T^2 ≤
        4 * C^(Fintype.card I + 1) * 3^Fintype.card I * G.card ∧
      ∀ x ∈ G, ∀ y, x ≠ y →
        score a w (fun i => (x i).val) (fun i => (y i).val) (z y) <
        score a w (fun i => (x i).val) (fun i => (x i).val) (z x) := by
  let Q : I → ℝ := fun i => q i
  have hp (i : I) : 0 < Q i := by unfold Q; exact_mod_cast hq i
  have hH' : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hC : 2 ≤ C := by rw [hc]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have hc0 : 0 < C := by linarith
  have ht2 : (H:ℝ) ≤ T^2 := by simpa using all ∅
  have hb := balance Q hp ht hH' all att
  let m := Fintype.card I
  let e := (H:ℝ) / T^2 / (C*3^m)
  have h3 : (1:ℝ) ≤ 3^m := one_le_pow₀ (by norm_num)
  have he : 0 < e := by unfold e; positivity
  have hC3 : 1 ≤ C*3^m := by nlinarith
  have he1 : e ≤ 1 := (div_le_self (by positivity : 0 ≤ (H:ℝ)/T^2) hC3).trans
    ((div_le_one (by positivity)).mpr ht2)
  have hpH : H < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by unfold searchCap; positivity)) ph
  have hpr : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  have pbig : 2*C*3^m*H < p := by
    rw [hc]
    unfold m
    unfold searchCap at ph
    exact_mod_cast ph
  have htwo : 2 ≤ e*p := by
    unfold e
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htH 2)
      (by positivity : 0 ≤ 2*C*3^m)
    have v := mul_le_mul_of_nonneg_right pbig.le hH'.le
    field_simp
    nlinarith only [u,v]
  let k := ⌊e*p⌋₊
  have hfloor : (k:ℝ) ≤ e*p := Nat.floor_le (by positivity)
  have hk : k ≤ p := Nat.cast_le (α:=ℝ) |>.mp (hfloor.trans (by nlinarith))
  have hl : e/2 ≤ (k:ℝ)/p := (le_div_iff₀ hpr).mpr (by
    have he' : e*p < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith)
  have hu := (div_le_iff₀ hpr).mpr hfloor
  let n := fun i => spanCount (Q i) C
  have hn (i : I) : n i ≤ q i := by
    have hqi := hp i
    have h : Q i / C < Q i := (div_lt_self hqi (by linarith))
    exact (Nat.floor_lt (by positivity : 0 ≤ Q i/C)).mpr h
  let u := fun (x : Pts n) i => (x i).val
  have hinj : Function.Injective u := by
    intro x y h
    exact funext fun i => Fin.ext (congrFun h i)
  have hbox (x : Pts n) (i : I) : u x i < p :=
    (x i).isLt.trans_le (hn i) |>.trans_le (hmax i) |>.trans hpH
  let r := fun i => ⌊Q i / T⌋₊
  let N : Pts n → Finset (Pts n) := hood r
  have irr (x : Pts n) : x ∉ N x := by simp [N,hood]
  have sparse (x : Pts n) : ((N x).card:ℝ) * ((k:ℝ)/p) ≤ 1/2 := by
    have hN : ((N x).card:ℝ) ≤ 3^m * load Q T :=
      le_trans (by exact_mod_cast count_hood r x) (load_bound Q hp ht)
    calc
      _ ≤ (3:ℝ)^m * load Q T * e := mul_le_mul hN hu (by positivity) ((Nat.cast_nonneg _).trans hN)
      _ = 1/C := by unfold e; field_simp; nlinarith [hb]
      _ ≤ _ := by rw [div_le_div_iff₀ hc0 (by norm_num : (0:ℝ)<2)]; linarith
  let W := (H:ℝ)/C
  let w := fun i => W/(Q i)^2
  have hw : 0 < W := by unfold W; positivity
  have hfar (x y : Pts n) (hne : x ≠ y) (hy : y ∉ N x) :
      (k:ℝ)/p ≤ gap w (fun i => u x i) (fun i => u y i) := by
    refine hu.trans (le_trans ?_ (far_gap Q hp ht hw x y hne hy))
    unfold e W
    have heq : (H:ℝ) / T^2 / (C*3^m) = ((H:ℝ)/C/T^2)/3^m := by field_simp
    rw [heq]
    exact div_le_self (by positivity) h3
  have hheight (s : Sample I (ZMod p)) (x : Pts n) :
      graph (intercept ((H:ℝ)/2) s) (tilt s) w (fun i => u x i) ∈ Set.Ico (0:ℝ) (H:ℝ) := by
    apply height hH Q hp (fun i => by unfold Q; exact_mod_cast hmax i) C hc (u x) _ s
    intro i
    have hqi := hp i
    have hx : u x i ≤ ⌊Q i / C⌋₊ := Nat.le_of_lt_succ (x i).isLt
    exact (Nat.cast_le.mpr hx).trans (Nat.floor_le (by positivity))
  obtain ⟨z,G,a,hdata,hg,hz,hs⟩ := sample_found hk u hinj hbox w (fun i => by unfold w; positivity)
    _ N irr sparse hfar hheight
  refine ⟨n,z,G,a,w,hn,rfl,rfl,hdata,hz,?_,hs⟩
  have hsize : (∏ i, Q i)/C^m ≤ (Fintype.card (Pts n) : ℝ) := by
    have h : (∏ i, Q i/C) ≤ ∏ i, (n i:ℝ) := by
      apply prod_le_prod
      · intro i _; have := hp i; positivity
      · intro i _
        simpa [n,spanCount] using (Nat.lt_floor_add_one (Q i/C)).le
    simpa [Pts,Fintype.card_pi,prod_div_distrib,prod_const,m] using h
  have h0 : 0 ≤ ∏ i, Q i := prod_nonneg fun i _ => (hp i).le
  have hlast : ((∏ i, Q i)/C^m)*(e/4) ≤ G.card :=
    le_trans (mul_le_mul hsize (by linarith : e/4 ≤ (k:ℝ)/p/2) (by positivity) (by positivity)) hg
  change (H:ℝ)*(∏ i, Q i)/T^2 ≤ 4*C^(m+1)*3^m * (G.card:ℝ)
  apply le_trans _ (mul_le_mul_of_nonneg_left hlast (by positivity : 0 ≤ 4*C^(m+1)*3^m))
  unfold e
  rw [pow_succ]
  field_simp
  ring_nf
  exact le_rfl
end Grid
