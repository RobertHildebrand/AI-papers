import Box
noncomputable section
open Finset
namespace Sector
open Grid
set_option maxHeartbeats 1600000
variable {I X : Type} [Fintype I] [Fintype X]
variable {p : ℕ} [Fact p.Prime]
theorem safe_round {k H : ℕ} (hk : k ≤ p) (u : X → I → ℕ)
    (inj : Function.Injective u) (box : ∀ x i, u x i < p)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (b : ℝ)
    (N : X → Finset X) (irr : ∀ x, x ∉ N x)
    (sparse : ∀ x, (N x).card * ((k:ℝ)/p) ≤ (1:ℝ)/2)
    (far : ∀ i j, i ≠ j → j ∉ N i →
      (k:ℝ)/p ≤ gap w (fun l => u i l) (fun l => u j l))
    (rangeH : ∀ (s : Sample I (ZMod p)) i,
      graph (intercept b s) (tilt s) w (fun l => u i l) ∈ Set.Ico ((H:ℝ)*3/8) (H:ℝ)) :
    ∃ (z : X → ℤ) (G : Finset X) (a : I → ℝ),
      (Fintype.card X : ℝ) * ((k:ℝ)/p/2) ≤ G.card ∧
      (∀ i, (H:ℝ)*3/8 - 1 ≤ z i ∧ z i < H) ∧
      (∀ i, 0 ≤ a i ∧ a i < 1) ∧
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
  refine ⟨z s,G,tilt s,hG,?_,?_,hscore⟩
  swap
  · intro i
    unfold tilt
    exact ⟨by positivity,(div_lt_one (by positivity : 0 < (p:ℝ))).mpr (by exact_mod_cast ZMod.val_lt _)⟩
  intro i
  have ran : (H:ℝ)*3/8 ≤ F s i ∧ F s i < H := rangeH s i
  obtain ⟨hl,hr⟩ := aux s i p le_rfl
  rw [small_mem le_rfl,div_self hpr] at hr
  have hu := hr.mp (ZMod.val_lt _)
  exact ⟨by linarith [ran.1],by exact_mod_cast hl.trans_lt ran.2⟩


theorem safe_height {p H : ℕ} [Fact p.Prime] (hH : 8 ≤ H)
    (q : I → ℝ) (hq : ∀ i, 0 < q i) (hqH : ∀ i, q i ≤ H)
    (C : ℝ) (hc : C = 8*((Fintype.card I:ℝ)+1))
    (x : I → ℕ) (hx : ∀ i, (x i:ℝ) ≤ q i/C) (s : Sample I (ZMod p)) :
    graph (intercept ((H:ℝ)/2) s) (tilt s) (fun i => ((H:ℝ)/C)/(q i)^2)
      (fun i => x i) ∈ Set.Ico ((H:ℝ)*3/8) (H:ℝ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  have hc1 : 1 ≤ C := by rw [hc]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have hc0 : 0 < C := by linarith
  have ht (v : ZMod p) : (v.val:ℝ)/p < 1 := (div_lt_one hpr).mpr (by exact_mod_cast v.val_lt)
  let W : ℝ := H/C
  have hw : 0 ≤ W := by unfold W; positivity
  have he : (Fintype.card I:ℝ)*W ≤ H/8 := by
    unfold W
    rw [← mul_div_assoc,div_le_iff₀ hc0,hc]
    nlinarith [Nat.cast_nonneg (α := ℝ) H]
  let term := fun i => tilt s i * x i - W/(q i)^2 * (x i)^2
  have hb (i : I) : -W ≤ term i ∧ term i ≤ W := by
    have hqi := hq i
    have h1 : (x i:ℝ) ≤ q i := (hx i).trans (div_le_self hqi.le hc1)
    have h2 : (x i:ℝ) ≤ W := (hx i).trans (div_le_div_of_nonneg_right (hqH i) hc0.le)
    have h3 : W/(q i)^2 * (x i)^2 ≤ W := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (q i)^2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) hw
    have ha : 0 ≤ tilt s i := by unfold tilt; positivity
    have hu : tilt s i ≤ 1 := (ht _).le
    unfold term
    constructor
    · linarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (x i))]
    · have h4 : 0 ≤ W/(q i)^2 * (x i)^2 := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) (x i)]
  have hl := sum_le_sum (s := univ) (fun i _ => (hb i).1)
  have hu := sum_le_sum (s := univ) (fun i _ => (hb i).2)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hl hu
  have h8 : (8:ℝ) ≤ H := by exact_mod_cast hH
  change (H:ℝ)*3/8 ≤ (H:ℝ)/2 + (s.2.val:ℝ)/p + ∑ i, term i ∧
      (H:ℝ)/2 + (s.2.val:ℝ)/p + ∑ i, term i < H
  constructor <;> linarith [ht s.2,show 0 ≤ (s.2.val:ℝ)/p by positivity]


end Sector
