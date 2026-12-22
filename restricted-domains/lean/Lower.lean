import Box
noncomputable section
open Finset
namespace Grid
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I]

def spanCount (q C : ℝ) := ⌊q/C⌋₊ + 1

theorem lower (q : I → ℕ) {H : ℕ} (hH : 8 ≤ H) (hq : ∀ i, 0 < q i)
    (hmax : ∀ i, q i ≤ H) (T : ℝ) (ht : 0 < T)
    (all : ∀ s : Finset I, (H:ℝ) * (∏ i ∈ s, (q i:ℝ)) ≤ T^(s.card+2))
    (att : ∃ s : Finset I, (H:ℝ) * (∏ i ∈ s, (q i:ℝ)) = T^(s.card+2))
    (C : ℝ) (hc : C = 8*((Fintype.card I:ℝ)+1)) :
    ∃ (n : I → ℕ) (z : Pts n → ℤ) (G : Finset (Pts n)) (a w : I → ℝ),
      (∀ i, n i ≤ q i) ∧ (∀ x, 0 ≤ z x ∧ z x < H) ∧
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
  obtain ⟨p,k,hprime,hpH,hk,hl,hu⟩ := density he he1 H
  letI : Fact p.Prime := ⟨hprime⟩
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
  obtain ⟨z,G,a,hg,hz,hs⟩ := rounded hk u hinj hbox w (fun i => by unfold w; positivity)
    _ N irr sparse hfar hheight
  refine ⟨n,z,G,a,w,hn,hz,?_,hs⟩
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
