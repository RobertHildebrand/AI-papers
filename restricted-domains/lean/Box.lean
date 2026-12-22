import Rounding
noncomputable section
open Finset
namespace Grid
variable {I : Type} [Fintype I]
abbrev Pts (n : I → ℕ) := (i : I) → Fin (n i)
def hood {n : I → ℕ} (r : I → ℕ) (x : Pts n) : Finset (Pts n) := by
  classical
  exact univ.filter (fun y => x ≠ y ∧ ∀ i,
    (y i).val ≤ (x i).val + r i ∧ (x i).val ≤ (y i).val + r i)

theorem count_hood {n : I → ℕ} (r : I → ℕ) (x : Pts n) :
    (hood r x).card ≤ ∏ i, (2*r i+1) := by
  classical
  let f : ↥(hood r x) → Pts (fun i => 2*r i+1) := fun y i =>
    ⟨(y.val i).val + r i - (x i).val, by
      have h := ((mem_filter.mp y.property).2.2 i).1
      change _ < 2 * r i + 1
      omega⟩
  have h : Function.Injective f := by
    intro y z he
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hy := ((mem_filter.mp y.property).2.2 i).2
    have hz := ((mem_filter.mp z.property).2.2 i).2
    have ht := congrArg Fin.val (congrFun he i)
    simp only [f] at ht
    omega
  simpa [Pts,Fintype.card_pi] using Fintype.card_le_of_injective f h

theorem far_gap {n : I → ℕ} (q : I → ℝ) (hq : ∀ i, 0 < q i)
    {T W : ℝ} (ht : 0 < T) (hw : 0 < W)
    (x y : Pts n) (hne : x ≠ y) (hy : y ∉ hood (fun i => ⌊q i/T⌋₊) x) :
    W/T^2 ≤ gap (fun i => W/(q i)^2) (fun i => (x i).val) (fun i => (y i).val) := by
  classical
  simp only [hood,mem_filter,mem_univ,true_and] at hy
  push Not at hy
  obtain ⟨i,hi⟩ := hy hne
  have ht' := Nat.lt_floor_add_one (q i/T)
  have hd : q i/T ≤ (y i).val - ((x i).val:ℝ) ∨
      q i/T ≤ (x i).val - ((y i).val:ℝ) := by
    by_cases a : (y i).val ≤ (x i).val + ⌊q i/T⌋₊
    · right
      have k : ((y i).val:ℝ) + ⌊q i/T⌋₊ + 1 ≤ (x i).val := by exact_mod_cast hi a
      linarith
    · left
      have k : ((x i).val:ℝ) + ⌊q i/T⌋₊ + 1 ≤ (y i).val := by exact_mod_cast lt_of_not_ge a
      linarith
  have hqi := hq i
  have hp : (q i/T)^2 ≤ (((y i).val:ℝ) - (x i).val)^2 := by
    have hp0 : 0 ≤ q i / T := by positivity
    rcases hd with h|h
    · exact pow_le_pow_left₀ hp0 h 2
    · rw [sub_sq_comm]
      exact pow_le_pow_left₀ hp0 h 2
  unfold gap
  calc
    W/T^2 = W/(q i)^2 * (q i/T)^2 := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ W/(q i)^2)).trans
      (single_le_sum (f := fun j => W/(q j)^2 * (((y j).val:ℝ)-(x j).val)^2)
        (fun j _ => by positivity) (mem_univ i))

theorem density {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (H : ℕ) :
    ∃ p k : ℕ, p.Prime ∧ H < p ∧ k ≤ p ∧ e/2 ≤ (k:ℝ)/p ∧ (k:ℝ)/p ≤ e := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/e)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (m+H+1)
  have hp' : (0:ℝ) < p := by exact_mod_cast hprime.pos
  have hp2 : 2 ≤ e*p := by
    have h : (m:ℝ) ≤ p := by exact_mod_cast (show m ≤ p by omega)
    rw [mul_comm]
    exact (div_le_iff₀ he).mp (hm.le.trans h)
  have hl := Nat.floor_le (show 0 ≤ e*p by positivity)
  refine ⟨p,⌊e*p⌋₊,hprime,by omega,?_,?_,(div_le_iff₀ hp').mpr hl⟩
  · have h : (⌊e*p⌋₊:ℝ) ≤ p := hl.trans (by nlinarith)
    exact_mod_cast h
  · rw [le_div_iff₀ hp']
    linarith [Nat.lt_floor_add_one (e*p)]

theorem height {p H : ℕ} [Fact p.Prime] (hH : 8 ≤ H)
    (q : I → ℝ) (hq : ∀ i, 0 < q i) (hqH : ∀ i, q i ≤ H)
    (C : ℝ) (hc : C = 8*((Fintype.card I:ℝ)+1))
    (x : I → ℕ) (hx : ∀ i, (x i:ℝ) ≤ q i/C) (s : Sample I (ZMod p)) :
    graph (intercept ((H:ℝ)/2) s) (tilt s) (fun i => ((H:ℝ)/C)/(q i)^2)
      (fun i => x i) ∈ Set.Ico (0:ℝ) (H:ℝ) := by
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
  change 0 ≤ (H:ℝ)/2 + (s.2.val:ℝ)/p + ∑ i, term i ∧
      (H:ℝ)/2 + (s.2.val:ℝ)/p + ∑ i, term i < H
  constructor <;> linarith [ht s.2,show 0 ≤ (s.2.val:ℝ)/p by positivity]

def load (q : I → ℝ) (T : ℝ) := ∏ i, max 1 (q i/T)

theorem load_bound (q : I → ℝ) (hq : ∀ i, 0 < q i) {T : ℝ} (ht : 0 < T) :
    ((∏ i, (2*⌊q i/T⌋₊+1) : ℕ) : ℝ) ≤ 3^(Fintype.card I) * load q T := by
  push_cast
  have he : (3:ℝ)^Fintype.card I * load q T = ∏ i, 3 * max 1 (q i/T) := by
    rw [prod_mul_distrib, prod_const,card_univ]; rfl
  rw [he]
  apply prod_le_prod (fun i _ => by positivity)
  intro i _
  have hp := hq i
  linarith [Nat.floor_le (show 0 ≤ q i/T by positivity),le_max_left (1:ℝ) (q i/T),
    le_max_right (1:ℝ) (q i/T)]

/-- A horizontal support attaining the balance equation yields the optimal cut. -/
theorem balance (q : I → ℝ) (hq : ∀ i, 0 < q i) {T H : ℝ} (ht : 0 < T) (hh : 0 < H)
    (all : ∀ s : Finset I, H * (∏ i ∈ s, q i) ≤ T^(s.card+2))
    (att : ∃ s : Finset I, H * (∏ i ∈ s, q i) = T^(s.card+2)) :
    H * load q T = T^2 := by
  classical
  have alg (s : Finset I) : H * (∏ i ∈ s, q i/T) = H*(∏ i ∈ s, q i) / T^s.card := by
    rw [prod_div_distrib,prod_const,mul_div_assoc]
  apply le_antisymm
  · let s := univ.filter (fun i => 1 ≤ q i/T)
    have hs : load q T = ∏ i ∈ s, q i/T := by
      unfold s load
      rw [prod_filter]
      apply prod_congr rfl
      intro i _
      split
      · exact max_eq_right (by assumption)
      · exact max_eq_left (le_of_not_ge (by assumption))
    rw [hs,alg,div_le_iff₀ (by positivity),mul_comm (T^2),← pow_add]
    exact all s
  · obtain ⟨s,hs⟩ := att
    have h1 : T^2 = H * (∏ i ∈ s, q i/T) := by
      rw [alg,hs,pow_add]; field_simp
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ hh.le
    rw [← show univ.filter (fun i => i ∈ s) = s from by ext; simp,prod_filter]
    apply prod_le_prod
    · intro i _
      have hi := hq i
      split <;> positivity
    · intro i _; split
      · exact le_max_right _ _
      · exact le_max_left _ _
end Grid
